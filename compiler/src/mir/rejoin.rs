//! Layout proofs across a rejoin.
//!
//! A typed property access whose receiver has another layout runs an
//! inline cache and rejoins the fast path. After the join nothing is known
//! about the receiver, so the next access through it would test its tag
//! and its class word again.
//!
//! This pass gives such a join a param that holds the receiver, typed with
//! the layout proven on the fast path, or `null` if the other path ran. A
//! later test of the same receiver for the same layout, with no fence in
//! between that kills the claim, tests that param's tag instead.

use std::collections::{BTreeMap, HashMap};

use crate::mir::entity::{Block, Inst, Value};
use crate::mir::func::{Edge, EdgeArg, Func};
use crate::mir::mem::root;
use crate::mir::module::Module;
use crate::mir::ops::{effects, ConstVal, KillSite, Opcode, UnboxKind};
use crate::mir::opt::{edge_kill, ok_output, Cfg};
use crate::mir::promote::split_edge;
use crate::mir::types::{is_subtype, KillPattern, ObjInfo, TagSet, Type, VSet};

/// A layout test of an object: `guard.layout`, preceded by the
/// `guard.unbox.obj` of a boxed receiver if both fail to the same block.
struct Test {
    /// The block whose terminator is the first of the guards.
    first: Block,
    /// The block whose terminator is the `guard.layout`.
    layout: Block,
    /// The object tested (`root`).
    object: Value,
    /// The object as the layout guard's `ok` edge passes it.
    proven: Value,
}

/// The join a test's two paths meet at, and the type of its param.
struct Join {
    block: Block,
    test: usize,
    info: ObjInfo,
}

/// Per block, the kills of its non-terminators and of each edge.
struct Kills {
    ops: Vec<KillPattern>,
    edges: Vec<Option<KillPattern>>,
}

fn kills(m: &Module, f: &Func, b: Block) -> Kills {
    let mut k = Kills { ops: vec![], edges: vec![] };
    for &i in &f.blocks[b].insts {
        let d = &f.insts[i];
        let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
        let fx = effects(&d.op, &tys, m);
        if d.op.kill_site(&fx) == KillSite::Op {
            k.ops.push(fx.kill);
        }
    }
    if let Some(t) = f.terminator(b) {
        k.edges = (0..f.insts[t].succs.len()).map(|n| edge_kill(m, f, t, n)).collect();
    }
    k
}

/// Forward must-availability of facts: `gen` adds facts at a block's
/// entry, `edge_gen` on an edge, and a fact goes where a fence kills its
/// type. Returns the facts at each block's entry.
fn available<K, V>(
    f: &Func,
    cfg: &Cfg,
    kills: &BTreeMap<Block, Kills>,
    ty: impl Fn(&V) -> Type,
    gen: &BTreeMap<Block, Vec<(K, V)>>,
    edge_gen: &BTreeMap<(Block, usize), (K, V)>,
) -> BTreeMap<Block, HashMap<K, V>>
where
    K: Copy + Eq + std::hash::Hash,
    V: Copy + PartialEq,
{
    let mut at: BTreeMap<Block, HashMap<K, V>> = BTreeMap::new();
    let enter = |b: Block, mut s: HashMap<K, V>| {
        s.extend(gen.get(&b).into_iter().flatten().copied());
        s
    };
    for r in &f.roots {
        at.insert(r.block, enter(r.block, HashMap::new()));
    }
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &cfg.rpo {
            let Some(mut s) = at.get(&b).cloned() else { continue };
            let k = &kills[&b];
            s.retain(|_, v| !k.ops.iter().any(|p| p.matches(&ty(v))));
            let Some(t) = f.terminator(b) else { continue };
            for (n, e) in f.insts[t].succs.iter().enumerate() {
                let mut out = s.clone();
                if let Some(p) = k.edges[n] {
                    out.retain(|_, v| !p.matches(&ty(v)));
                }
                if let Some(&(key, v)) = edge_gen.get(&(b, n)) {
                    out.insert(key, v);
                }
                let new = match at.get(&e.block) {
                    None => enter(e.block, out),
                    Some(old) => {
                        let own = gen.get(&e.block);
                        let is_own = |k: &K| own.is_some_and(|g| g.iter().any(|(x, _)| x == k));
                        old.iter().filter(|(k, v)| is_own(k) || out.get(k) == Some(v)).map(|(k, v)| (*k, *v)).collect()
                    }
                };
                if at.get(&e.block) != Some(&new) {
                    at.insert(e.block, new);
                    changed = true;
                }
            }
        }
    }
    at
}

/// Returns how many tests now use a join's param.
pub fn reuse_layout_tests(m: &Module, f: &mut Func) -> usize {
    let cfg = Cfg::new(f);
    let mut preds: BTreeMap<Block, Vec<Inst>> = BTreeMap::new();
    let mut from: BTreeMap<Inst, Block> = BTreeMap::new();
    for &b in &cfg.rpo {
        if let Some(t) = f.terminator(b) {
            from.insert(t, b);
            for e in &f.insts[t].succs {
                preds.entry(e.block).or_default().push(t);
            }
        }
    }
    let mut fixed: Vec<Block> = f.roots.iter().map(|r| r.block).collect();
    fixed.extend(f.loops.iter().flat_map(|l| [l.header, l.preheader]));

    let mut tests: Vec<Test> = vec![];
    for &b in &cfg.rpo {
        let Some(t) = f.terminator(b) else { continue };
        let d = &f.insts[t];
        let Opcode::GuardLayout { .. } = d.op else { continue };
        let Some(proven) = ok_output(f, &d.succs[0]) else { continue };
        if preds[&d.succs[0].block].len() != 1 {
            continue;
        }
        // The unbox guard before it.
        let first = match preds.get(&b).map(|p| &p[..]) {
            Some(&[u]) if f.insts[u].op == Opcode::GuardUnbox(UnboxKind::Obj) && !fixed.contains(&b) => {
                let ud = &f.insts[u];
                let passed = ok_output(f, &ud.succs[0]) == Some(d.args[0]) && ud.succs[0].block == b;
                if passed && ud.succs[1] == d.succs[1] && f.blocks[b].insts.len() == 1 {
                    from[&u]
                } else {
                    b
                }
            }
            _ => b,
        };
        tests.push(Test {
            first,
            layout: b,
            object: root(f, d.args[0], &preds),
            proven,
        });
    }
    if tests.len() < 2 {
        return 0;
    }

    // Where each test's two paths meet: the first block on from its `ok`
    // edge which that edge doesn't dominate.
    let mut joins: Vec<Join> = vec![];
    for (n, x) in tests.iter().enumerate() {
        let t = f.terminator(x.layout).unwrap();
        let (ok, fail) = (f.insts[t].succs[0].block, f.insts[t].succs[1].block);
        let mut b = ok;
        for _ in 0..8 {
            if !cfg.dominates(ok, b) {
                break;
            }
            match f.terminator(b).and_then(|t| f.insts[t].succs.first()) {
                Some(e) => b = e.block,
                None => break,
            }
        }
        let meets = !cfg.dominates(ok, b)
            && !fixed.contains(&b)
            && cfg.dominates(x.first, b)
            && preds[&b].iter().all(|p| {
                let p = from[p];
                cfg.dominates(ok, p) || cfg.dominates(fail, p)
            });
        let Type::Obj(info) = f.values[x.proven].ty else { continue };
        if meets {
            joins.push(Join { block: b, test: n, info });
        }
    }

    // The proven object, on the edges into its join. A join is of no use if
    // its fast path loses the proof on the way.
    let kills: BTreeMap<Block, Kills> = cfg.rpo.iter().map(|&b| (b, kills(m, f, b))).collect();
    let edge_gen: BTreeMap<(Block, usize), (usize, Value)> =
        joins.iter().map(|x| ((tests[x.test].layout, 0), (x.test, tests[x.test].proven))).collect();
    let proven_at = available(f, &cfg, &kills, |&v: &Value| f.values[v].ty, &BTreeMap::new(), &edge_gen);
    let proven_on = |f: &Func, p: Block, edge: usize, test: usize| {
        let v = *proven_at.get(&p)?.get(&test)?;
        let k = &kills[&p];
        let ty = &f.values[v].ty;
        (!k.ops.iter().chain(&k.edges[edge]).any(|x| x.matches(ty))).then_some(v)
    };
    joins.retain(|x| {
        let t = f.terminator(tests[x.test].layout).unwrap();
        let ok = f.insts[t].succs[0].block;
        preds[&x.block].iter().map(|t| from[t]).filter(|&p| cfg.dominates(ok, p)).all(|p| {
            f.succs(p)
                .into_iter()
                .enumerate()
                .filter(|&(_, s)| s == x.block)
                .all(|(n, _)| proven_on(f, p, n, x.test).is_some())
        })
    });

    // Which joins' params are valid where, by object and join.
    let mut gen: BTreeMap<Block, Vec<((Value, usize), usize)>> = BTreeMap::new();
    for (j, x) in joins.iter().enumerate() {
        gen.entry(x.block).or_default().push(((tests[x.test].object, j), j));
    }
    let at = available(f, &cfg, &kills, |&j| Type::Obj(joins[j].info), &gen, &BTreeMap::new());

    // The join each test can use.
    let mut uses: Vec<(usize, usize)> = vec![];
    for (n, x) in tests.iter().enumerate() {
        let Some(s) = at.get(&x.first) else { continue };
        let want = f.values[x.proven].ty;
        let k = &kills[&x.first];
        let hit = s
            .keys()
            .filter(|&&(o, j)| {
                let have = Type::Obj(joins[j].info);
                o == x.object
                    && joins[j].test != n
                    && is_subtype(&have, &want)
                    && !k.ops.iter().any(|p| p.matches(&have))
            })
            .map(|&(_, j)| j)
            .min();
        if let Some(j) = hit {
            uses.push((n, j));
        }
    }
    let mut params: BTreeMap<usize, Value> = BTreeMap::new();
    let used: Vec<usize> = {
        let mut u: Vec<usize> = uses.iter().map(|&(_, j)| j).collect();
        u.sort_unstable();
        u.dedup();
        u
    };
    for &j in &used {
        let Join { block, info, test } = joins[j];
        let tags = TagSet::OBJECT.union(TagSet::prims(crate::opsem::PRIM_NULL));
        let ty = Type::Val(VSet { tags, obj: info, ..VSet::tags(tags) });
        // Every way in, unreachable ones too.
        for p in f.layout.clone() {
            let Some(t) = f.terminator(p) else { continue };
            for n in 0..f.insts[t].succs.len() {
                if f.insts[t].succs[n].block != block {
                    continue;
                }
                let v = proven_on(f, p, n, test);
                // A fence's edge can't pass the claim, not even with a null.
                let (p, t, n) = match edge_kill(m, f, t, n) {
                    Some(k) if v.is_none() && k.matches(&ty) => {
                        let nb = split_edge(f, t, n);
                        (nb, f.terminator(nb).unwrap(), 0)
                    }
                    _ => (p, t, n),
                };
                let (op, args, rty) = match v {
                    Some(v) => (Opcode::Box, vec![v], Type::Val(VSet { obj: info, ..VSet::tags(TagSet::OBJECT) })),
                    None => (Opcode::ConstVal(ConstVal::Null), vec![], Type::val(TagSet::prims(crate::opsem::PRIM_NULL))),
                };
                let (_, r) = f.add_inst(p, op, args, &[rty], vec![]);
                let i = f.blocks[p].insts.pop().unwrap();
                let end = f.blocks[p].insts.len() - 1;
                f.blocks[p].insts.insert(end, i);
                f.inst_frame[i] = f.inst_frame[t];
                f.insts[t].succs[n].args.push(EdgeArg::Value(r[0]));
            }
        }
        let w = f.add_param(block, ty);
        params.insert(j, w);
    }

    for &(n, j) in &uses {
        let x = &tests[n];
        let info = joins[j].info;
        let t = f.terminator(x.first).unwrap();
        let g = f.terminator(x.layout).unwrap();
        // The layout guard's successor, entered with the param's object.
        let to = f.add_block();
        let o = f.add_param(to, Type::Obj(info));
        let mut ok = f.insts[g].succs[0].clone();
        let want = f.values[x.proven].ty;
        let v = if want == Type::Obj(info) {
            o
        } else {
            f.add_inst(to, Opcode::Weaken, vec![o], &[want], vec![]).1[0]
        };
        // The unboxed object, for the uses that aren't the layout guard's.
        if x.first != x.layout {
            let old = f.insts[g].args[0];
            let ty = f.values[old].ty;
            let same = f.add_inst(to, Opcode::Weaken, vec![o], &[ty], vec![]).1[0];
            for a in &mut ok.args {
                if *a == EdgeArg::Value(old) {
                    *a = EdgeArg::Value(same);
                }
            }
            crate::mir::opt::replace_values(f, &BTreeMap::from([(old, same)]));
            // Nothing else enters the layout guard's block.
            f.layout.retain(|&b| b != x.layout);
        }
        for a in &mut ok.args {
            if *a == EdgeArg::Out(0) {
                *a = EdgeArg::Value(v);
            }
        }
        f.add_inst(to, Opcode::Jump, vec![], &[], vec![ok]);
        for &i in &f.blocks[to].insts.clone() {
            f.inst_frame[i] = f.inst_frame[t];
        }
        let d = &mut f.insts[t];
        d.op = Opcode::GuardUnbox(UnboxKind::Obj);
        d.args = vec![params[&j]];
        d.succs[0] = Edge { block: to, args: vec![EdgeArg::Out(0)] };
    }
    uses.len()
}

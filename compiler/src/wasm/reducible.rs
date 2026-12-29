//! Gives every loop of a function body a single entry, without duplicating
//! code.
//!
//! An onramp into a nested loop, and a generator's resume, enter the loops
//! around their target from the side (docs/MIR.md §5.2). Wasm has no such
//! control flow, and waffle's own reducer removes it by copying blocks: once
//! per set of skipped loop headers, which can be exponentially many.
//!
//! Here, a loop with several entries gets a dispatch block as its header:
//!
//! ```plain
//!   entry -> H        entry -> D(0)
//!   side  -> T        side  -> D(1)       D(label): label ? T : H
//!   latch -> H        latch -> D(0)
//! ```
//!
//! `H` is one of the entries, preferably the header that MIR declares, so that
//! the loop only dispatches where it starts its next iteration. The edges from
//! inside the loop to `T` stay as they are. Then the same is done for the loops
//! inside, for which `D` is outside.
//!
//! No other values change. If a definition outside the loop dominated a use
//! inside, it dominates all entries, so it dominates `D`. For a definition
//! inside, the paths that `D` adds enter the loop where other paths already did.

use std::collections::{BTreeMap, BTreeSet};
use waffle::entity::EntityRef;
use waffle::{Block, BlockTarget, FunctionBody, Operator, Terminator, Type, Value};

/// Give every loop in `body` a single entry. `headers` are the blocks that
/// should stay loop headers if they are one of a loop's entries. Returns the
/// number of dispatch blocks added.
pub fn make_reducible(body: &mut FunctionBody, headers: &BTreeSet<Block>) -> Result<usize, String> {
    let mut added = 0;
    let live: BTreeSet<Block> = reachable(body).into_iter().collect();
    // Dispatch blocks are live, too.
    let first_added = body.blocks.len();
    let mut regions: Vec<Vec<Block>> = vec![live.iter().copied().collect()];
    while let Some(region) = regions.pop() {
        for mut blocks in cycles(body, &region) {
            let inside: BTreeSet<Block> = blocks.iter().copied().collect();
            let entries: Vec<Block> = blocks
                .iter()
                .copied()
                .filter(|&b| {
                    b == body.entry
                        || body.blocks[b].preds.iter().any(|p| !inside.contains(p) && (live.contains(p) || p.index() >= first_added))
                })
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            let header = *entries.iter().find(|b| headers.contains(b)).unwrap_or(&entries[0]);
            if entries.len() == 1 {
                blocks.retain(|&b| b != header);
            } else {
                add_dispatch(body, &inside, &entries, header)?;
                added += 1;
            }
            regions.push(blocks);
        }
    }
    if added > 0 {
        // waffle must not have to reduce the body: it could take exponential
        // time and memory.
        body.verify_reducible().map_err(|e| format!("BUG: irreducible body ({e})"))?;
    }
    Ok(added)
}

fn reachable(body: &FunctionBody) -> Vec<Block> {
    let mut seen = BTreeSet::from([body.entry]);
    let mut work = vec![body.entry];
    while let Some(b) = work.pop() {
        work.extend(body.blocks[b].succs.iter().copied().filter(|&s| seen.insert(s)));
    }
    seen.into_iter().collect()
}

/// The strongly connected components of `region` that contain a cycle
/// (Tarjan's algorithm).
fn cycles(body: &FunctionBody, region: &[Block]) -> Vec<Vec<Block>> {
    let ids: BTreeMap<Block, usize> = region.iter().enumerate().map(|(i, &b)| (b, i)).collect();
    let succs: Vec<Vec<usize>> = region
        .iter()
        .map(|&b| body.blocks[b].succs.iter().filter_map(|s| ids.get(s).copied()).collect())
        .collect();
    let n = region.len();
    let (mut index, mut low, mut on_stack) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut stack, mut result, mut next) = (vec![], vec![], 0);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        // Each node with the position of its next successor to visit.
        let mut work = vec![(root, 0)];
        while let Some((v, k)) = work.pop() {
            if k == 0 {
                (index[v], low[v]) = (next, next);
                next += 1;
                stack.push(v);
                on_stack[v] = true;
            } else {
                // Back from the successor visited last.
                low[v] = low[v].min(low[succs[v][k - 1]]);
            }
            let mut k = k;
            while k < succs[v].len() && index[succs[v][k]] != usize::MAX {
                let s = succs[v][k];
                if on_stack[s] {
                    low[v] = low[v].min(index[s]);
                }
                k += 1;
            }
            if k < succs[v].len() {
                work.push((v, k + 1));
                work.push((succs[v][k], 0));
            } else if low[v] == index[v] {
                let mut component = vec![];
                loop {
                    let s = stack.pop().unwrap();
                    on_stack[s] = false;
                    component.push(region[s]);
                    if s == v {
                        break;
                    }
                }
                if component.len() > 1 || succs[v].contains(&v) {
                    result.push(component);
                }
            }
        }
    }
    result
}

/// Make a dispatch block the only entry of the loop `inside`: every edge to
/// `header`, and every edge from outside to another of `entries`, goes there.
fn add_dispatch(
    body: &mut FunctionBody,
    inside: &BTreeSet<Block>,
    entries: &[Block],
    header: Block,
) -> Result<(), String> {
    let mut targets = vec![header];
    targets.extend(entries.iter().copied().filter(|&b| b != header));
    // The dispatch block's params: the label, then for each type as many as the
    // target with the most params of that type has. The targets share them.
    let mut counts: BTreeMap<u8, (Type, usize)> = BTreeMap::new();
    let slots: Vec<Vec<(u8, usize)>> = targets
        .iter()
        .map(|&t| {
            let mut used: BTreeMap<u8, usize> = BTreeMap::new();
            body.blocks[t]
                .params
                .iter()
                .map(|&(ty, _)| {
                    let key = type_key(ty)?;
                    let slot = used.entry(key).or_default();
                    *slot += 1;
                    let count = counts.entry(key).or_insert((ty, 0));
                    count.1 = count.1.max(*slot);
                    Ok((key, *slot - 1))
                })
                .collect()
        })
        .collect::<Result<_, String>>()?;
    let dispatch = body.add_block();
    let label = body.add_blockparam(dispatch, Type::I32);
    let mut params: BTreeMap<(u8, usize), Value> = BTreeMap::new();
    for (&key, &(ty, n)) in &counts {
        for i in 0..n {
            params.insert((key, i), body.add_blockparam(dispatch, ty));
        }
    }
    let preds: BTreeSet<Block> = targets.iter().flat_map(|&t| body.blocks[t].preds.iter().copied()).collect();
    for from in preds {
        let internal = inside.contains(&from);
        let mut terminator = std::mem::take(&mut body.blocks[from].terminator);
        let mut labels: Vec<(usize, u32)> = vec![];
        let mut i = 0;
        terminator.visit_targets(|t| {
            if let Some(k) = targets.iter().position(|&b| b == t.block) {
                if k == 0 || !internal {
                    labels.push((i, u32::try_from(k).unwrap()));
                }
            }
            i += 1;
        });
        for (i, k) in labels {
            let value = body.add_op(from, Operator::I32Const { value: k }, &[], &[Type::I32]);
            // Params that the target doesn't have get a constant. Passing the
            // dispatch block's own param from inside the loop would keep it
            // live in the whole loop.
            let mut args = params.clone();
            for (&(key, _), arg) in &mut args {
                let (ty, _) = counts[&key];
                *arg = body.add_op(from, zero(ty), &[], &[ty]);
            }
            terminator.update_target(i, |t| {
                for (&slot, &arg) in slots[k as usize].iter().zip(&t.args) {
                    args.insert(slot, arg);
                }
                t.block = dispatch;
                t.args = std::iter::once(value).chain(args.values().copied()).collect();
            });
        }
        body.blocks[from].terminator = terminator;
    }
    let target = |k: usize| BlockTarget {
        block: targets[k],
        args: slots[k].iter().map(|slot| params[slot]).collect(),
    };
    let side = if targets.len() == 2 {
        target(1)
    } else {
        let side = body.add_block();
        body.blocks[side].terminator = Terminator::Select {
            value: label,
            targets: (0..targets.len()).map(target).collect(),
            default: target(0),
        };
        BlockTarget { block: side, args: vec![] }
    };
    body.blocks[dispatch].terminator = Terminator::CondBr {
        cond: label,
        if_true: side,
        if_false: target(0),
    };
    if body.entry == header {
        return Err("the function's entry is a loop header with other entries".into());
    }
    body.recompute_edges();
    Ok(())
}

fn type_key(ty: Type) -> Result<u8, String> {
    Ok(match ty {
        Type::I32 => 0,
        Type::I64 => 1,
        Type::F32 => 2,
        Type::F64 => 3,
        _ => return Err(format!("a loop entry has a param of type {ty}")),
    })
}

fn zero(ty: Type) -> Operator {
    match ty {
        Type::I32 => Operator::I32Const { value: 0 },
        Type::I64 => Operator::I64Const { value: 0 },
        Type::F32 => Operator::F32Const { value: 0 },
        _ => Operator::F64Const { value: 0 },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use waffle::cfg::CFGInfo;
    use waffle::{ConstVal, FuncDecl, GlobalData, InterpContext, InterpResult, Module, SignatureData};

    /// xorshift32
    struct Rng(u32);
    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 17;
            self.0 ^= self.0 << 5;
            self.0 as usize % n
        }
    }

    /// Build a function whose blocks have the successors `succs`; block 0 is
    /// the entry. It returns a hash of the blocks it executed and the values it
    /// saw there, after a fixed number of blocks.
    fn build(module: &mut Module, succs: &[Vec<usize>], rng: &mut Rng) -> FunctionBody {
        let hash = module.globals.push(GlobalData { ty: Type::I32, value: Some(1), mutable: true });
        let steps = module.globals.push(GlobalData { ty: Type::I32, value: Some(0), mutable: true });
        let sig = module.signatures.push(SignatureData { params: vec![Type::I32], returns: vec![Type::I32] });
        let mut body = FunctionBody::new(module, sig);
        let mut blocks = vec![body.entry];
        blocks.extend((1..succs.len()).map(|_| body.add_block()));
        // The dominators, from a copy with only the edges.
        let mut shape = body.clone();
        for (b, succs) in succs.iter().enumerate() {
            let mut targets: Vec<BlockTarget> =
                succs.iter().map(|&s| BlockTarget { block: blocks[s], args: vec![] }).collect();
            let terminator = match targets.pop() {
                Some(default) => Terminator::Select { value: Value::invalid(), targets, default },
                None => Terminator::Return { values: vec![] },
            };
            shape.blocks[blocks[b]].terminator = terminator;
        }
        shape.recompute_edges();
        let cfg = CFGInfo::new(&shape);
        let types = [Type::I32, Type::I64];
        for &b in &blocks[1..] {
            for _ in 0..rng.below(4) {
                body.add_blockparam(b, types[rng.below(2)]);
            }
        }
        let i32_op = |body: &mut FunctionBody, b: Block, op: Operator, args: &[Value]| body.add_op(b, op, args, &[Type::I32]);
        let mut defs: Vec<Value> = vec![];
        for (k, &b) in blocks.iter().enumerate() {
            // A value that depends on all params.
            let mut v = i32_op(&mut body, b, Operator::I32Const { value: k as u32 + 7 }, &[]);
            for (ty, p) in body.blocks[b].params.clone() {
                let p = match ty {
                    Type::I32 => p,
                    _ => i32_op(&mut body, b, Operator::I32WrapI64, &[p]),
                };
                let c = i32_op(&mut body, b, Operator::I32Const { value: 31 }, &[]);
                let m = i32_op(&mut body, b, Operator::I32Mul, &[v, c]);
                v = i32_op(&mut body, b, Operator::I32Add, &[m, p]);
            }
            defs.push(v);
        }
        for (k, &b) in blocks.iter().enumerate() {
            // Mix in a value of a dominating block, and count the step.
            let mut h = body.add_op(b, Operator::GlobalGet { global_index: hash }, &[], &[Type::I32]);
            let dominating: Vec<Value> =
                (0..blocks.len()).filter(|&d| cfg.dominates(blocks[d], b)).map(|d| defs[d]).collect();
            for v in [defs[k], *dominating.get(rng.below(dominating.len().max(1))).unwrap_or(&defs[k])] {
                let c = i32_op(&mut body, b, Operator::I32Const { value: 0x0100_0193 }, &[]);
                let m = i32_op(&mut body, b, Operator::I32Mul, &[h, c]);
                h = i32_op(&mut body, b, Operator::I32Xor, &[m, v]);
            }
            body.add_op(b, Operator::GlobalSet { global_index: hash }, &[h], &[]);
            let n = body.add_op(b, Operator::GlobalGet { global_index: steps }, &[], &[Type::I32]);
            let one = i32_op(&mut body, b, Operator::I32Const { value: 1 }, &[]);
            let n = i32_op(&mut body, b, Operator::I32Add, &[n, one]);
            body.add_op(b, Operator::GlobalSet { global_index: steps }, &[n], &[]);
            let limit = i32_op(&mut body, b, Operator::I32Const { value: 60 }, &[]);
            let done = i32_op(&mut body, b, Operator::I32GtU, &[n, limit]);
            let (stop, go) = (body.add_block(), body.add_block());
            let to = |block| BlockTarget { block, args: vec![] };
            body.set_terminator(b, Terminator::CondBr { cond: done, if_true: to(stop), if_false: to(go) });
            body.set_terminator(stop, Terminator::Return { values: vec![h] });
            let mut targets: Vec<BlockTarget> = vec![];
            for &s in &succs[k] {
                let mut args = vec![];
                for (ty, _) in body.blocks[blocks[s]].params.clone() {
                    let c = i32_op(&mut body, go, Operator::I32Const { value: rng.below(1000) as u32 }, &[]);
                    let v = i32_op(&mut body, go, Operator::I32Add, &[h, c]);
                    args.push(match ty {
                        Type::I32 => v,
                        _ => body.add_op(go, Operator::I64ExtendI32U, &[v], &[ty]),
                    });
                }
                targets.push(BlockTarget { block: blocks[s], args });
            }
            let terminator = match targets.pop() {
                None => Terminator::Return { values: vec![h] },
                Some(default) => {
                    let sh = i32_op(&mut body, go, Operator::I32Const { value: 9 }, &[]);
                    let high = i32_op(&mut body, go, Operator::I32ShrU, &[h, sh]);
                    let n = i32_op(&mut body, go, Operator::I32Const { value: targets.len() as u32 + 1 }, &[]);
                    let value = i32_op(&mut body, go, Operator::I32RemU, &[high, n]);
                    Terminator::Select { value, targets, default }
                }
            };
            body.set_terminator(go, terminator);
        }
        body
    }

    fn run(module: &mut Module, body: &FunctionBody, arg: u32) -> u32 {
        let sig = module.signatures.iter().last().unwrap();
        let f = module.funcs.push(FuncDecl::Body(sig, "f".into(), body.clone()));
        let mut interp = InterpContext::new(module).unwrap();
        interp.fuel = 100_000;
        match interp.call(module, f, &[ConstVal::I32(arg)]) {
            InterpResult::Ok(values) => values[0].as_u32().unwrap(),
            r => panic!("{r:?}"),
        }
    }

    /// Random graphs behave the same afterwards, and every loop has one entry.
    #[test]
    fn random_graphs() {
        let mut rng = Rng(0x1234_5678);
        let mut irreducible = 0;
        for _ in 0..1500 {
            let n = 3 + rng.below(10);
            // Nothing branches to the entry, as in lowered bodies.
            let succs: Vec<Vec<usize>> =
                (0..n).map(|_| (0..1 + rng.below(3)).map(|_| 1 + rng.below(n - 1)).collect()).collect();
            let mut module = Module::empty();
            let original = build(&mut module, &succs, &mut rng);
            original.validate().unwrap();
            irreducible += usize::from(original.verify_reducible().is_err());
            let headers = (0..rng.below(4)).map(|_| Block::new(rng.below(n))).collect();
            let mut body = original.clone();
            let added = make_reducible(&mut body, &headers).unwrap();
            assert_eq!(added == 0, original.verify_reducible().is_ok());
            body.validate().unwrap();
            body.verify_reducible().unwrap();
            for arg in 0..4 {
                assert_eq!(run(&mut module, &original, arg), run(&mut module, &body, arg), "{succs:?}");
            }
        }
        assert!(irreducible > 300, "only {irreducible} irreducible graphs");
    }

    /// Small loops inside loops with several entries, for which waffle's
    /// reducer makes an exponential number of copies.
    #[test]
    fn no_blowup() {
        // Three nested loops, entered at each level, around 60 small loops.
        const SMALL: usize = 60;
        let first = 7;
        let last = first + 2 * SMALL;
        let mut succs = vec![vec![1, 2], vec![4], vec![3, 5], vec![6, 4], vec![5], vec![6], vec![first]];
        for i in 0..SMALL {
            let b = first + 2 * i;
            succs.push(vec![b + 1, b + 2]);
            succs.push(vec![b, b + 2]);
        }
        succs.push(vec![6, 5, 4, last + 1]);
        succs.push(vec![]);
        let mut module = Module::empty();
        let mut body = build(&mut module, &succs, &mut Rng(1));
        let before = body.blocks.len();
        assert!(body.verify_reducible().is_err());
        make_reducible(&mut body, &BTreeSet::new()).unwrap();
        body.verify_reducible().unwrap();
        assert!(body.blocks.len() < before + 10);
        body.compile().unwrap();
    }
}

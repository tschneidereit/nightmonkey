//! Assigns the locals of an encoded body anew, so that values which are only
//! moved from one local to another stay in the same one.
//!
//! waffle gives each block parameter a local, and each branch to the block sets
//! it, mostly from another local. A local also has several values that have
//! nothing to do with each other. So this splits the accesses of each local into
//! webs first: a `local.get` belongs to the same web as each `local.set` whose
//! value it can read. The two webs of a move become one if they are never live
//! at the same time.

use super::compact::{Code, Kind, Label, Liveness, TYPES};
use waffle::wasmparser::ValType;

const NONE: u32 = u32::MAX;
/// The number of locals of each type among which to choose by the instruction
/// that computes a value.
const PREFERRED: u64 = 24;
/// How many parts of lifetimes to compare in a body.
const MAX_WORK: usize = 20_000_000;

/// An inclusive range of points. The points before and after instruction `i` are
/// `2 * i` and `2 * i + 1`.
type Range = (u32, u32);

#[derive(Default)]
struct Webs {
    /// A union-find forest.
    parent: Vec<u32>,
    /// The local that a web had.
    local: Vec<u32>,
    /// Where a web is live, in order. Only roots have ranges.
    live: Vec<Vec<Range>>,
}

impl Webs {
    fn add(&mut self, local: u32) -> u32 {
        self.parent.push(self.parent.len() as u32);
        self.local.push(local);
        self.live.push(vec![]);
        self.parent.len() as u32 - 1
    }

    fn root(&mut self, mut w: u32) -> u32 {
        while self.parent[w as usize] != w {
            let up = self.parent[self.parent[w as usize] as usize];
            self.parent[w as usize] = up;
            w = up;
        }
        w
    }

    /// The root with the smaller number stays one, so a web of a parameter does.
    fn unite(&mut self, a: u32, b: u32) -> u32 {
        let (a, b) = (self.root(a), self.root(b));
        self.parent[a.max(b) as usize] = a.min(b);
        a.min(b)
    }

    fn add_range(&mut self, w: u32, (start, end): Range) {
        let w = self.root(w);
        match self.live[w as usize].last_mut() {
            Some(last) if last.1 + 1 >= start => last.1 = last.1.max(end),
            _ => self.live[w as usize].push((start, end)),
        }
    }
}

fn overlap(a: &[Range], b: &[Range]) -> bool {
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i].1 < b[j].0 {
            i += 1;
        } else if b[j].1 < a[i].0 {
            j += 1;
        } else {
            return true;
        }
    }
    false
}

/// The webs of the live locals after each instruction that isn't a straight
/// line, in order.
struct After {
    inst: u32,
    webs: std::ops::Range<usize>,
}

struct Builder<'a> {
    webs: Webs,
    liveness: &'a Liveness,
    /// The web of each local.
    current: Vec<u32>,
    /// The webs of the locals that are live where branches to a label go. `None`
    /// until there is a branch.
    at_label: Vec<Option<Vec<u32>>>,
    reached: bool,
}

impl Builder<'_> {
    /// Control goes to `label` from here.
    fn edge(&mut self, label: Label) {
        if !self.reached {
            return;
        }
        let live = self.liveness.at(label);
        match self.at_label[label as usize].take() {
            Some(webs) => {
                for (&w, l) in webs.iter().zip(live) {
                    self.webs.unite(w, self.current[l as usize]);
                }
                self.at_label[label as usize] = Some(webs);
            }
            None => self.at_label[label as usize] = Some(live.map(|l| self.current[l as usize]).collect()),
        }
    }
}

impl Code {
    /// Returns without a change if the instructions aren't as expected. They
    /// refer to the bytes in `code`.
    pub(super) fn coalesce(&mut self, params: u32, code: &[u8]) {
        let locals = params as usize + self.declared.len();
        let liveness = self.liveness(locals);
        if liveness.at_entry().any(|l| l >= params) {
            return;
        }
        let Some((mut webs, web_of)) = self.webs(params, locals, &liveness) else { return };
        drop(liveness);

        // Merge the webs of moves.
        let moves = self.moves();
        let mut work = 0;
        for &(get, set) in &moves {
            let (a, b) = (webs.root(web_of[get]), webs.root(web_of[set]));
            let (a, b) = (a.min(b), a.max(b));
            // Parameters stay where they are.
            if a == b || b < params || work > MAX_WORK {
                continue;
            }
            let (live_a, live_b) = (&webs.live[a as usize], &webs.live[b as usize]);
            work += live_a.len() + live_b.len();
            if overlap(live_a, live_b) {
                continue;
            }
            let mut live = std::mem::take(&mut webs.live[a as usize]);
            live.append(&mut webs.live[b as usize]);
            live.sort_unstable();
            webs.unite(a, b);
            webs.live[a as usize] = live;
        }

        let mut roots: Vec<(Range, u32)> = vec![];
        for w in params..webs.parent.len() as u32 {
            if let (true, Some(first), Some(last)) =
                (webs.parent[w as usize] == w, webs.live[w as usize].first(), webs.live[w as usize].last())
            {
                roots.push(((first.0, last.1), w));
            }
        }
        roots.sort_unstable();
        let mut number: Vec<u32> = (0..webs.parent.len() as u32).map(|w| if w < params { w } else { NONE }).collect();
        let mut declared: Vec<ValType> = vec![];
        for &ty in TYPES {
            let of_type = roots.iter().filter(|r| self.declared[(webs.local[r.1 as usize] - params) as usize] == ty);
            // The end of the last lifetime in each local. A local is free again
            // after it. As the lifetimes are sorted by their start, a new local
            // is only needed if all are busy, whichever of them are chosen.
            let mut busy: Vec<u32> = vec![];
            for ((start, end), _) in of_type.clone() {
                match busy.iter_mut().find(|b| **b < *start) {
                    Some(b) => *b = *end,
                    None => busy.push(*end),
                }
            }
            busy.fill(0);
            // Which local is the first free one depends on the other values that
            // are live. The instruction that computes the value is the same for
            // the same code, so choosing by it gives equal code more often.
            for &((start, end), w) in of_type {
                let from = self.preferred(start, code).min(busy.len());
                let l = (from..busy.len()).chain(0..from).find(|&l| busy[l] < start).unwrap();
                busy[l] = end;
                number[w as usize] = params + (declared.len() + l) as u32;
            }
            declared.extend(busy.iter().map(|_| ty));
        }
        for (i, &w) in web_of.iter().enumerate() {
            if w != NONE {
                let l = number[webs.root(w) as usize];
                let kind = &mut self.insts[i].kind;
                *kind = match *kind {
                    Kind::Get(_) => Kind::Get(l),
                    Kind::Set(_) => Kind::Set(l),
                    _ => Kind::Tee(l),
                };
            }
        }
        self.declared = declared;

        for (get, set) in moves {
            let Kind::Get(l) = self.insts[get].kind else { continue };
            let changed = |k: Kind| matches!(k, Kind::Set(x) | Kind::Tee(x) if x == l);
            if self.insts[set].kind == Kind::Set(l) && !self.insts[get..set].iter().any(|x| changed(x.kind)) {
                self.insts[get].kind = Kind::Removed;
                self.insts[set].kind = Kind::Removed;
            }
        }
    }

    /// The local to prefer for a value that is live from the point `start`,
    /// among those of its type.
    fn preferred(&self, start: u32, code: &[u8]) -> usize {
        let set = start as usize / 2;
        let Some(inst) = self.insts[..set].iter().rfind(|x| x.kind != Kind::Removed) else { return 0 };
        let bytes = match inst.kind {
            // The numbers of locals and patched immediates differ between bodies.
            Kind::Get(_) | Kind::Set(_) | Kind::Tee(_) | Kind::Patched => &[],
            _ => &code[inst.start as usize..inst.end as usize],
        };
        let hash = bytes.iter().fold(0u64, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(23));
        ((hash >> 40) % PREFERRED) as usize
    }

    /// The webs, with their ranges, and the web that each instruction accesses.
    /// The webs `0..params` are those of the parameters.
    fn webs(&self, params: u32, locals: usize, liveness: &Liveness) -> Option<(Webs, Vec<u32>)> {
        let mut b = Builder {
            webs: Webs::default(),
            liveness,
            current: vec![NONE; locals],
            at_label: vec![None; self.open.len()],
            reached: true,
        };
        for l in 0..params {
            b.current[l as usize] = b.webs.add(l);
        }
        let mut web_of = vec![NONE; self.insts.len()];
        let mut after: Vec<After> = vec![];
        let mut after_webs: Vec<(u32, u32)> = vec![];
        // The webs where the second halves of the `if`s around start.
        let mut at_else: Vec<(Vec<u32>, bool)> = vec![];
        let mut sets = liveness.after();
        for (i, inst) in self.insts.iter().enumerate() {
            match inst.kind {
                Kind::Get(l) => {
                    if b.current[l as usize] == NONE {
                        return None;
                    }
                    web_of[i] = b.current[l as usize];
                    continue;
                }
                Kind::Set(l) | Kind::Tee(l) => {
                    let w = if l < params { l } else { b.webs.add(l) };
                    b.current[l as usize] = w;
                    web_of[i] = w;
                    continue;
                }
                Kind::Loop(l) => {
                    b.edge(l);
                    continue;
                }
                Kind::If(l) if self.has_else(l) => at_else.push((b.current.clone(), b.reached)),
                Kind::If(l) | Kind::BrIf(l) | Kind::BrUnless(l) => b.edge(l),
                Kind::Else(l) => {
                    b.edge(l);
                    (b.current, b.reached) = at_else.pop()?;
                }
                Kind::End(0) => b.reached = false,
                Kind::End(l) => {
                    if !matches!(self.insts[self.open[l as usize]].kind, Kind::Loop(_)) {
                        b.edge(l);
                        b.reached = b.at_label[l as usize].is_some();
                        for (&w, l) in b.at_label[l as usize].iter().flatten().zip(liveness.at(l)) {
                            b.current[l as usize] = w;
                        }
                    }
                }
                Kind::Br(l) => {
                    b.edge(l);
                    b.reached = false;
                }
                Kind::BrTable(t) => {
                    for &l in &self.tables[t as usize] {
                        b.edge(l);
                    }
                    b.reached = false;
                }
                Kind::Exit => b.reached = false,
                _ => continue,
            }
            let live = sets.next()?;
            let start = after_webs.len();
            if b.reached {
                after_webs.extend(live.map(|l| (l, b.current[l as usize])));
            }
            after.push(After { inst: i as u32, webs: start..after_webs.len() });
        }
        let ranges = b.webs;
        Some((self.ranges(params, ranges, &web_of, liveness, &after, &after_webs), web_of))
    }

    /// Find where the webs are live.
    fn ranges(
        &self,
        params: u32,
        mut webs: Webs,
        web_of: &[u32],
        liveness: &Liveness,
        after: &[After],
        after_webs: &[(u32, u32)],
    ) -> Webs {
        let locals = params as usize + self.declared.len();
        // The live locals, and each one's web and the point since which it's live.
        let mut live: Vec<u32> = vec![];
        let mut since: Vec<(u32, u32)> = vec![(NONE, 0); locals];
        for l in liveness.at_entry() {
            live.push(l);
            since[l as usize] = (l, 0);
        }
        let mut after = after.iter().peekable();
        for (i, &w) in web_of.iter().enumerate() {
            let (before, behind) = (2 * i as u32, 2 * i as u32 + 1);
            match self.insts[i].kind {
                Kind::Get(l) => {
                    if since[l as usize].0 == NONE {
                        webs.add_range(w, (before, before));
                    } else if !liveness.live[i] {
                        let (w, start) = std::mem::replace(&mut since[l as usize], (NONE, 0));
                        webs.add_range(w, (start, before));
                    }
                }
                Kind::Set(l) | Kind::Tee(l) => {
                    let (old, start) = since[l as usize];
                    if old != NONE {
                        webs.add_range(old, (start, before));
                    }
                    since[l as usize] = (NONE, 0);
                    // Even a value that nobody reads replaces what is there.
                    webs.add_range(w, (behind, behind));
                    if liveness.live[i] {
                        since[l as usize] = (w, behind);
                        live.push(l);
                    }
                }
                _ => {}
            }
            if let Some(a) = after.next_if(|a| a.inst == i as u32) {
                for l in live.drain(..) {
                    let (w, start) = std::mem::replace(&mut since[l as usize], (NONE, 0));
                    if w != NONE {
                        webs.add_range(w, (start, before));
                    }
                }
                for &(l, w) in &after_webs[a.webs.clone()] {
                    since[l as usize] = (w, behind);
                    live.push(l);
                }
            }
        }
        webs
    }

    /// The `local.get`s whose values go directly into a `local.set`, and that.
    fn moves(&self) -> Vec<(usize, usize)> {
        let mut moves = vec![];
        let mut stack: Vec<usize> = vec![];
        let mut around: Vec<usize> = vec![];
        for (i, inst) in self.insts.iter().enumerate() {
            if inst.kind == Kind::Removed {
                continue;
            }
            if let (Kind::Set(_), Some(&from)) = (inst.kind, stack.last()) {
                if matches!(self.insts[from].kind, Kind::Get(_)) {
                    moves.push((from, i));
                }
            }
            stack.truncate(stack.len().saturating_sub(inst.pops as usize));
            stack.extend((0..inst.pushes).map(|_| i));
            match inst.kind {
                Kind::Block(_) | Kind::Loop(_) | Kind::If(_) => around.push(stack.len()),
                Kind::Else(_) => stack.truncate(around.last().copied().unwrap_or(0)),
                Kind::End(_) => stack.truncate(around.pop().unwrap_or(0)),
                _ => {}
            }
        }
        moves
    }
}

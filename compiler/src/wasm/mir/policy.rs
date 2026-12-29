//! Which scripts get a MIR body, by size (`docs/MIR.md` §11). A MIR body takes
//! several times the space of the baseline body that the script has as well.

use super::{build, MAX_MIR_INSTS};
use crate::bytecode::Script;
use crate::facts::LikelyFacts;
use crate::ids::{Names, ScriptId};
use crate::options::Options;
use crate::wasm::translate::{scan_loop_intervals, TranslateCtx};
use rayon::prelude::*;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

/// The average size in Wasm of a MIR instruction, in bytes.
const BYTES_PER_INST: usize = 75;

/// The size of a program's MIR bodies per byte of bytecode, at the high end.
const MAX_BYTES_PER_BYTECODE: usize = 125;

/// How much smaller a body with inlined calls must be than one without. A script
/// loses far less without inlining than without a MIR body.
const INLINING_DIVISOR: usize = 16;

/// How much inlined calls may add to a larger body, in percent.
const INLINING_PERCENT: usize = 30;

/// The reason of scripts that get no MIR body because of its size.
pub const OVER_CUTOFF: &str = "MIR body over the size cutoff";

/// The reason of scripts that never ran, by the profile.
pub const NEVER_RAN: &str = "never ran, by the profile";

/// How likely a script runs often, as far as the calls show that the analysis has
/// resolved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Heat {
    /// It ran often, by the profile.
    Often,
    /// It has a loop, is called from one, or is a function that the program made with
    /// the Function constructor. Template engines, validators and the like do that so
    /// that a function they call often is fast.
    Loop,
    /// A script that is called from a loop calls it, maybe through others.
    Reachable,
    Unknown,
    /// It has callers, but none that a loop reaches, as far as is known: at least
    /// one is reachable from a script without a known caller.
    Called,
    /// It has callers, but none that a loop reaches.
    Cold,
}

/// The heat of every script of a program that isn't unknown.
#[derive(Default)]
pub struct Heats(HashMap<ScriptId, Heat>);

/// The size up to which a script of unknown heat gets a MIR body, in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cutoff(pub usize);

/// The estimated sizes of the MIR body of a script.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sizes {
    pub heat: Heat,
    pub full: usize,
    /// Without inlined calls.
    pub plain: usize,
}

/// How a script is compiled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Full,
    NoInlining,
    Baseline,
}

/// The estimated size of a body of `insts` instructions.
pub fn estimate(insts: usize) -> usize {
    insts * BYTES_PER_INST
}

impl Heats {
    pub fn new<'a>(scripts: impl Iterator<Item = (ScriptId, &'a Script)>, facts: &LikelyFacts, root: ScriptId) -> Heats {
        let mut generated = vec![];
        let loops: HashMap<ScriptId, _> = scripts
            .map(|(sid, s)| {
                if s.pos.as_ref().is_some_and(|pos| pos.generated) {
                    generated.push(sid);
                }
                (sid, scan_loop_intervals(s))
            })
            .collect();
        let mut callees: HashMap<ScriptId, Vec<ScriptId>> = HashMap::default();
        let mut called: HashSet<ScriptId> = HashSet::default();
        let mut hot: HashSet<ScriptId> = HashSet::default();
        for (site, targets) in facts.scripted_call_sites() {
            let pc = site.pc.get();
            let in_loop = loops.get(&site.script).is_some_and(|l| l.iter().any(|&(start, end)| start <= pc && pc < end));
            for &target in targets {
                called.insert(target);
                callees.entry(site.script).or_default().push(target);
                if in_loop {
                    hot.insert(target);
                }
            }
        }
        // The scripts and all that they call, maybe through others.
        let reach = |from: HashSet<ScriptId>| {
            let mut work: Vec<ScriptId> = from.iter().copied().collect();
            let mut reached = from;
            while let Some(sid) = work.pop() {
                for &callee in callees.get(&sid).into_iter().flatten() {
                    if reached.insert(callee) {
                        work.push(callee);
                    }
                }
            }
            reached
        };
        // The top level runs once.
        let unknown = reach(loops.keys().copied().filter(|sid| *sid != root && !called.contains(sid)).collect());
        let reached = reach(hot.clone());
        let mut heats: HashMap<ScriptId, Heat> = called
            .into_iter()
            .map(|sid| (sid, if unknown.contains(&sid) { Heat::Called } else { Heat::Cold }))
            .collect();
        heats.extend(reached.into_iter().map(|sid| (sid, Heat::Reachable)));
        heats.extend(hot.into_iter().map(|sid| (sid, Heat::Loop)));
        heats.extend(loops.iter().filter(|(_, l)| !l.is_empty()).map(|(&sid, _)| (sid, Heat::Loop)));
        for sid in generated {
            heats.entry(sid).or_insert(Heat::Loop);
        }
        Heats(heats)
    }

    /// Sets the heat of the scripts that ran often.
    pub fn add_often(&mut self, scripts: impl Iterator<Item = ScriptId>) {
        self.0.extend(scripts.map(|sid| (sid, Heat::Often)));
    }

    pub fn get(&self, sid: ScriptId) -> Heat {
        self.0.get(&sid).copied().unwrap_or(Heat::Unknown)
    }
}

impl Cutoff {
    /// Every script gets a MIR body.
    pub const NONE: Cutoff = Cutoff(usize::MAX);

    /// The largest MIR body for a script of this heat.
    fn limit(self, heat: Heat) -> usize {
        match heat {
            Heat::Often => usize::MAX,
            Heat::Loop => self.0.saturating_mul(8),
            Heat::Reachable => self.0.saturating_mul(2),
            Heat::Unknown => self.0,
            Heat::Called => self.0 / 2,
            Heat::Cold => self.0 / 4,
        }
    }

    pub fn allows_inlining(self, heat: Heat, full: usize) -> bool {
        let limit = if heat == Heat::Called { self.limit(Heat::Cold) } else { self.limit(heat) };
        full <= limit / INLINING_DIVISOR
    }

    pub fn allows(self, heat: Heat, size: usize) -> bool {
        size <= self.limit(heat)
    }

    /// Whether a body too large for `allows_inlining` keeps its inlined calls,
    /// because it would be almost as large without them.
    pub fn keeps_inlining(self, heat: Heat, full: usize, plain: usize) -> bool {
        let added = full.saturating_sub(plain);
        self.allows(heat, full) && added.saturating_mul(100) <= plain.saturating_mul(INLINING_PERCENT)
    }

    pub fn verdict(self, s: &Sizes) -> Verdict {
        if self.allows_inlining(s.heat, s.full) || self.keeps_inlining(s.heat, s.full, s.plain) {
            Verdict::Full
        } else if self.allows(s.heat, s.plain) {
            Verdict::NoInlining
        } else {
            Verdict::Baseline
        }
    }

    /// The largest cutoff with which bodies of these sizes take at most `budget`
    /// bytes, but at least `min`.
    fn for_budget(sizes: &[Sizes], min: usize, budget: usize) -> Cutoff {
        let total = |cutoff: Cutoff| -> usize {
            sizes
                .iter()
                .map(|s| match cutoff.verdict(s) {
                    Verdict::Full => s.full,
                    Verdict::NoInlining => s.plain,
                    Verdict::Baseline => 0,
                })
                .sum()
        };
        if total(Cutoff::NONE) <= budget {
            return Cutoff::NONE;
        }
        let largest = sizes.iter().map(|s| s.full).max().unwrap_or(0);
        let (mut low, mut high) = (min, min.max(largest.saturating_mul(4 * INLINING_DIVISOR)));
        while low < high {
            let mid = low + (high - low).div_ceil(2);
            if total(Cutoff(mid)) <= budget {
                low = mid;
            } else {
                high = mid - 1;
            }
        }
        Cutoff(low)
    }

    /// The cutoff for a program. The sizes of all bodies are only estimated, which
    /// takes building them, if the program may be too large to go without one.
    pub fn of_program(
        ctx: &TranslateCtx,
        names: &Names,
        opts: &Options,
        scripts: &[(ScriptId, &Script)],
        heats: &Heats,
    ) -> Cutoff {
        let (small, max) = (opts.small_mir_bytes(), opts.max_mir_bytes());
        let bytecode: usize = scripts.iter().map(|(_, s)| s.bytecode.len()).sum();
        if bytecode.saturating_mul(MAX_BYTES_PER_BYTECODE) <= small.min(max) {
            return Cutoff::NONE;
        }
        let sizes: Vec<Sizes> =
            scripts.par_iter().map(|&(sid, script)| Sizes::of(ctx, names, sid, script, heats.get(sid))).collect();
        let cutoff = Cutoff::for_budget(&sizes, opts.mir_cutoff(), small);
        Cutoff(cutoff.0.min(Cutoff::for_budget(&sizes, 0, max).0))
    }
}

impl Sizes {
    /// The sizes are 0 for a script that MIR declines.
    fn of(ctx: &TranslateCtx, names: &Names, sid: ScriptId, script: &Script, heat: Heat) -> Sizes {
        let size = |inlining| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                match build::build(ctx, names, sid, script, false, inlining) {
                    Ok((_, f)) if f.insts.len() <= MAX_MIR_INSTS => {
                        (estimate(f.insts.len()), !f.inline_frames.is_empty())
                    }
                    _ => (0, false),
                }
            }))
            .unwrap_or((0, false))
        };
        let (full, inlines) = size(true);
        Sizes { heat, full, plain: if inlines { size(false).0 } else { full } }
    }
}

/// What the cutoff left out, for `--stats`.
#[derive(Default)]
pub struct Tally {
    no_inlining: usize,
    baseline: usize,
    saved: usize,
}

impl Tally {
    pub fn add(&mut self, verdict: Verdict, saved: usize) {
        match verdict {
            Verdict::Full => {}
            Verdict::NoInlining => self.no_inlining += 1,
            Verdict::Baseline => self.baseline += 1,
        }
        self.saved += saved;
    }

    pub fn summary(&self, cutoff: Cutoff) -> String {
        if cutoff == Cutoff::NONE {
            return "night: no MIR size cutoff".to_string();
        }
        format!(
            "night: MIR size cutoff {} bytes: {} scripts without MIR body, {} without inlining, about {} bytes left out",
            cutoff.0, self.baseline, self.no_inlining, self.saved
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::facts::CallResolution;
    use crate::ids::{Pc, Site};

    fn sizes(full: usize, plain: usize, heat: Heat) -> Sizes {
        Sizes { heat, full, plain }
    }

    #[test]
    fn verdicts() {
        let c = Cutoff(100 * INLINING_DIVISOR);
        let limit = c.0;
        let verdict = |full, plain, heat| c.verdict(&sizes(full, plain, heat));
        assert_eq!(verdict(100, 10, Heat::Unknown), Verdict::Full);
        assert_eq!(verdict(101, 10, Heat::Unknown), Verdict::NoInlining);
        // Inlining that adds little to the size is kept.
        assert_eq!(verdict(130, 100, Heat::Unknown), Verdict::Full);
        assert_eq!(verdict(131, 100, Heat::Unknown), Verdict::NoInlining);
        assert_eq!(verdict(limit + 1, limit, Heat::Unknown), Verdict::NoInlining);
        assert_eq!(verdict(limit + 2, limit + 1, Heat::Unknown), Verdict::Baseline);
        // The limit for each heat.
        assert_eq!(verdict(limit + 2, limit + 1, Heat::Reachable), Verdict::Full);
        assert_eq!(verdict(8 * limit, 8 * limit, Heat::Loop), Verdict::Full);
        assert_eq!(verdict(limit / 4 + 1, limit / 4 + 1, Heat::Cold), Verdict::Baseline);
        assert_eq!(verdict(limit / 2, limit / 2, Heat::Called), Verdict::Full);
        assert_eq!(verdict(limit / 2 + 1, limit / 2 + 1, Heat::Called), Verdict::Baseline);
        assert_eq!(verdict(100 / 4 + 1, 10, Heat::Called), Verdict::NoInlining);
        assert_eq!(verdict(1 << 40, 1, Heat::Often), Verdict::Full);
        assert_eq!(Cutoff::NONE.verdict(&sizes(1 << 40, 1, Heat::Unknown)), Verdict::Full);
    }

    /// A script whose callers are all known to run once is cold. One that a script
    /// without a known caller reaches may run often.
    #[test]
    fn heats_by_what_is_known_of_the_callers() {
        let script = Script {
            bytecode: vec![crate::opcodes::JSOp::RetRval as u8],
            addr: 0,
            gcthings: vec![],
            resume_offsets: vec![],
            try_notes: vec![],
            scope_notes: vec![],
            body_scope: None,
            nargs: 0,
            is_generator_or_async: false,
            is_class_ctor: false,
            strict: true,
            has_mapped_args: false,
            pos: None,
        };
        let sid = ScriptId::new;
        // The top level (0) calls 1, and 2 has no known caller.
        let mut facts = LikelyFacts::default();
        for (from, to) in [(0, 1), (1, 3), (2, 4), (4, 5), (1, 5)] {
            facts.call_sites.insert(Site::new(sid(from), Pc::new(to)), CallResolution::Scripted(vec![sid(to)]));
        }
        let heats = Heats::new((0..6).map(|i| (sid(i), &script)), &facts, sid(0));
        let heat = [Heat::Unknown, Heat::Cold, Heat::Unknown, Heat::Cold, Heat::Called, Heat::Called];
        assert_eq!([0, 1, 2, 3, 4, 5].map(|i| heats.get(sid(i))), heat);
    }

    /// The largest cutoff within the budget is taken, or `min` if that is larger.
    #[test]
    fn cutoff_for_a_budget() {
        let u = Heat::Unknown;
        let all = [sizes(10, 10, u), sizes(50, 20, u), sizes(300, 300, Heat::Loop), sizes(400, 400, u)];
        let cutoff = |min, budget| Cutoff::for_budget(&all, min, budget);
        assert_eq!(cutoff(0, 760), Cutoff::NONE);
        assert_eq!(cutoff(0, 729), Cutoff(399));
        assert_eq!(cutoff(0, 329), Cutoff(37));
        assert_eq!(cutoff(200, 329), Cutoff(200));
        assert_eq!(cutoff(0, 9), Cutoff(9));
        assert_eq!(Cutoff::for_budget(&[], 1000, 0), Cutoff::NONE);
    }
}

//! Profiles: which code of a program ran in earlier runs (`docs/PROFILE.md`). A
//! profile only changes what is compiled and how, never what the program does.

use crate::bytecode::Script;
use crate::ids::{Pc, ScriptId};
use crate::options::{ColdBlocks, ColdFunctions, Options};
use crate::source::{Source, SourceObject};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::fmt::Write;

/// The first and the last line of a section.
pub const HEADER: &str = "night-profile 1";
pub const FOOTER: &str = "end";

/// The share of all counts that the scripts that ran often have together, in percent.
const OFTEN_PERCENT: u128 = 95;

/// A function's name in profiles: a hash of its own code, which stays the same if
/// other code changes. Functions with the same code share it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct FunctionKey(pub u64);

impl std::fmt::Display for FunctionKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:016x}", self.0)
    }
}

/// 64-bit FNV-1a.
struct Hash(u64);

impl Hash {
    fn new() -> Hash {
        Hash(0xcbf2_9ce4_8422_2325)
    }

    fn bytes(&mut self, bytes: impl IntoIterator<Item = u8>) {
        for b in bytes {
            self.0 = (self.0 ^ u64::from(b)).wrapping_mul(0x100_0000_01b3);
        }
    }

    fn word(&mut self, w: u64) {
        self.bytes(w.to_le_bytes());
    }
}

impl FunctionKey {
    pub fn of(source: &Source, script: &Script) -> FunctionKey {
        let mut h = Hash::new();
        let flags = [script.is_generator_or_async, script.is_class_ctor, script.strict, script.has_mapped_args];
        h.word(u64::from(script.nargs));
        h.bytes(flags.map(u8::from));
        h.word(script.bytecode.len() as u64);
        h.bytes(script.bytecode.iter().copied());
        for &gc in &script.gcthings {
            if gc.is_other() {
                h.bytes([0]);
            } else if let SourceObject::String(s) = source.object(gc) {
                h.word(s.chars().len() as u64 + 2);
                h.bytes(s.chars().iter().flat_map(|c| c.to_le_bytes()));
            } else {
                h.bytes([1]);
            }
        }
        FunctionKey(h.0)
    }
}

/// How often each basic block of a function ran, by its first pc. The others ran 0
/// times.
type Blocks = HashMap<Pc, u64>;

/// The sum of the sections of any number of profiles.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Profile {
    functions: HashMap<FunctionKey, Blocks>,
}

impl Profile {
    /// Adds the sections in `text`, and ignores everything outside of them.
    pub fn add(&mut self, text: &str) -> Result<(), String> {
        let mut in_section = false;
        let mut function = None;
        for (i, line) in text.lines().enumerate() {
            let bad = |what: &str| format!("line {}: {what}", i + 1);
            let line = line.trim_end();
            if !in_section {
                in_section = line == HEADER;
                function = None;
                continue;
            }
            let mut words = line.split(' ');
            match words.next().unwrap_or("") {
                FOOTER => in_section = false,
                "f" => {
                    let key = words.next().unwrap_or("");
                    // Functions with keys of other forms are skipped.
                    function = u64::from_str_radix(key, 16).ok().filter(|_| key.len() == 16).map(FunctionKey);
                }
                "blocks" => {
                    let Some(key) = function else { continue };
                    let blocks = self.functions.entry(key).or_default();
                    for word in words.filter(|w| !w.is_empty()) {
                        let (pc, n) = word
                            .split_once(':')
                            .and_then(|(pc, n)| Some((pc.parse().ok()?, n.parse::<u64>().ok()?)))
                            .ok_or_else(|| bad("expected `<pc>:<count>`"))?;
                        let sum = blocks.entry(Pc::new(pc)).or_default();
                        *sum = sum.saturating_add(n);
                    }
                }
                _ => {}
            }
        }
        if in_section {
            return Err(format!("the last section has no `{FOOTER}` line"));
        }
        Ok(())
    }

    pub fn read(paths: &[String]) -> Result<Profile, String> {
        let mut profile = Profile::default();
        for path in paths {
            let bytes = std::fs::read(path).map_err(|e| format!("profile {path}: {e}"))?;
            profile.add(&String::from_utf8_lossy(&bytes)).map_err(|e| format!("profile {path}: {e}"))?;
        }
        Ok(profile)
    }
}

/// The profile's data about the scripts of a program.
#[derive(Default)]
pub struct Known {
    /// The scripts that the profile has.
    scripts: HashMap<ScriptId, Blocks>,
    cold_functions: ColdFunctions,
    cold_blocks: ColdBlocks,
    /// How many scripts the profile doesn't have.
    unknown: usize,
    /// The scripts that ran often (`often`).
    often: HashSet<ScriptId>,
    /// The functions' names, for the profile that an instrumented program writes.
    names: HashMap<u32, String>,
}

impl Known {
    pub fn new<'a>(
        source: &Source,
        opts: &Options,
        scripts: impl Iterator<Item = (ScriptId, &'a Script)>,
    ) -> Result<Known, String> {
        let mut known =
            Known { cold_functions: opts.cold_functions, cold_blocks: opts.cold_blocks, ..Known::default() };
        if opts.profile_generate {
            known.names = crate::wasm::function_names(source);
        }
        if let Some(seed) = opts.profile_random {
            known.scripts = scripts.map(|(sid, s)| (sid, random(seed, FunctionKey::of(source, s), s))).collect();
        } else if !opts.profile_use.is_empty() {
            let profile = Profile::read(&opts.profile_use)?;
            for (sid, script) in scripts {
                match profile.functions.get(&FunctionKey::of(source, script)) {
                    Some(blocks) => {
                        known.scripts.insert(sid, blocks.clone());
                    }
                    None => known.unknown += 1,
                }
            }
        }
        known.often = often(&known.scripts);
        Ok(known)
    }

    /// Whether the script is one of the few that ran most of the time.
    pub fn ran_often(&self, sid: ScriptId) -> bool {
        self.often.contains(&sid)
    }

    pub fn name(&self, sid: ScriptId) -> Option<&str> {
        self.names.get(&sid.get()).map(String::as_str)
    }

    /// Whether the profile has the script, and no block of it ran.
    pub fn never_ran(&self, sid: ScriptId) -> bool {
        self.scripts.get(&sid).is_some_and(|b| b.values().all(|&n| n == 0))
    }

    /// The line about the profile in `--stats`.
    pub fn summary(&self) -> Option<String> {
        if self.scripts.is_empty() && self.unknown == 0 {
            return None;
        }
        let cold = self.scripts.keys().filter(|&&sid| self.never_ran(sid)).count();
        Some(format!(
            "night: profile: {} scripts ran, {cold} never ran, {} aren't in it",
            self.scripts.len() - cold,
            self.unknown
        ))
    }

    /// Whether the script stays interpreted.
    pub fn interpreted(&self, sid: ScriptId) -> bool {
        self.cold_functions == ColdFunctions::Interpreted && self.never_ran(sid)
    }

    /// Whether the basic block at `pc` never ran.
    fn cold(&self, sid: ScriptId, pc: Pc) -> bool {
        self.scripts.get(&sid).is_some_and(|b| b.get(&pc).is_none_or(|&n| n == 0))
    }

    /// Whether MIR code exits instead of running the basic block at `pc`.
    pub fn exits(&self, sid: ScriptId, pc: Pc) -> bool {
        self.cold_blocks == ColdBlocks::Exit && self.cold(sid, pc)
    }

    /// Whether baseline code for the basic block at `pc` has no inline fast paths.
    pub fn compact(&self, sid: ScriptId, pc: Pc) -> bool {
        self.cold_functions == ColdFunctions::Compact && self.cold(sid, pc)
    }
}

/// The scripts whose basic blocks ran most, as many as it takes for `OFTEN_PERCENT` of all
/// the basic blocks that the program ran.
fn often(scripts: &HashMap<ScriptId, Blocks>) -> HashSet<ScriptId> {
    let mut counts: Vec<(u128, ScriptId)> =
        scripts.iter().map(|(&sid, b)| (b.values().map(|&n| u128::from(n)).sum(), sid)).filter(|x| x.0 > 0).collect();
    counts.sort_unstable_by(|a, b| b.cmp(a));
    let total: u128 = counts.iter().map(|x| x.0).sum();
    let mut before = 0;
    let mut often = HashSet::default();
    for (n, sid) in counts {
        if before * 100 >= total * OFTEN_PERCENT {
            break;
        }
        before += n;
        often.insert(sid);
    }
    often
}

/// A profile made up from `seed`, by which a third of the functions and of the other
/// functions' blocks never ran.
fn random(seed: u32, key: FunctionKey, script: &Script) -> Blocks {
    let ran = |pc: u32| {
        let mut h = Hash::new();
        h.word(u64::from(seed));
        h.word(key.0);
        h.word(u64::from(pc));
        (h.0 >> 32) % 3 != 0
    };
    if !ran(u32::MAX) {
        return Blocks::default();
    }
    let leaders = crate::wasm::baseline::layout::leaders(script);
    leaders.into_iter().filter(|pc| pc.get() == 0 || ran(pc.get())).map(|pc| (pc, 1)).collect()
}

/// The table with which an instrumented program writes its profile: per function, the
/// text of its `f` line, and the pc and counter of each block
/// (`night_profile_write`).
#[derive(Default)]
pub struct Table {
    bytes: Vec<u8>,
}

impl Table {
    /// Adds a function with the counters of its blocks. `name` and `position` are only
    /// for readers.
    pub fn add(&mut self, key: FunctionKey, name: Option<&str>, position: Option<(u32, u32)>, blocks: &[(Pc, u32)]) {
        let mut line = format!("f {key}");
        let name: String = name.unwrap_or("-").chars().map(|c| if c.is_whitespace() { '_' } else { c }).collect();
        let _ = write!(line, " {}", if name.is_empty() { "-" } else { &name });
        if let Some((l, c)) = position {
            let _ = write!(line, " {l}:{c}");
        }
        self.word(u32::try_from(line.len()).unwrap());
        self.bytes.extend_from_slice(line.as_bytes());
        self.bytes.resize(self.bytes.len().next_multiple_of(4), 0);
        self.word(u32::try_from(blocks.len()).unwrap());
        for &(pc, counter) in blocks {
            self.word(pc.get());
            self.word(counter);
        }
    }

    fn word(&mut self, w: u32) {
        self.bytes.extend_from_slice(&w.to_le_bytes());
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn profile(texts: &[&str]) -> Result<Profile, String> {
        let mut p = Profile::default();
        for t in texts {
            p.add(t)?;
        }
        Ok(p)
    }

    const A: &str = "night-profile 1\nf 00000000000000aa a 1:1\nblocks 0:3 7:1\nf 00000000000000bb\nblocks\nend\n";

    /// The counts of all sections add up, in one file or several. A function that
    /// ran in one of them ran.
    #[test]
    fn sections_add_up() {
        let b = "noise\nnight-profile 1\nf 00000000000000bb\nblocks 0:2\nf 00000000000000aa\nblocks 7:4 9:1\nend\n";
        let p = profile(&[A, b]).unwrap();
        assert_eq!(p, profile(&[&format!("{A}{b}")]).unwrap());
        let blocks = |k, b: &[(u32, u64)]| {
            assert_eq!(p.functions[&FunctionKey(k)], b.iter().map(|&(pc, n)| (Pc::new(pc), n)).collect::<Blocks>());
        };
        blocks(0xaa, &[(0, 3), (7, 5), (9, 1)]);
        blocks(0xbb, &[(0, 2)]);
        // Two functions with the same code, of which only the second one ran.
        let p = profile(&["night-profile 1\nf 00000000000000aa\nblocks\nf 00000000000000aa\nblocks 0:4\nend\n"]).unwrap();
        assert_eq!(p.functions[&FunctionKey(0xaa)], [(Pc::new(0), 4)].into_iter().collect::<Blocks>());
    }

    /// Text outside of sections, records of unknown kinds and functions with keys of
    /// other forms are skipped. A function without `blocks` isn't known.
    #[test]
    fn unknown_text_is_skipped() {
        let text = "f 00000000000000cc\nblocks 0:1\nnight-profile 1\nf 00000000000000aa\ntypes 4 r int32:9\n\
                    f @3:4 g\nblocks 0:1\nend\nblocks x\n";
        assert_eq!(profile(&[text]).unwrap(), Profile::default());
    }

    /// A damaged profile is an error, not a profile by which less code ran.
    #[test]
    fn damaged_profiles_are_errors() {
        assert!(profile(&[&A.replace("7:1", "7")]).is_err());
        assert!(profile(&[A.strip_suffix("end\n").unwrap()]).is_err());
    }

    /// The scripts with the most counts ran often, until 95% of all counts are theirs.
    /// The one that reaches the share is included, and none that didn't run.
    #[test]
    fn scripts_that_ran_often() {
        let of = |counts: &[u64]| {
            let blocks = |n: u64| [(Pc::new(0), n / 2), (Pc::new(5), n - n / 2)].into_iter().collect::<Blocks>();
            let scripts = (0..).zip(counts).map(|(i, &n)| (ScriptId::new(i), blocks(n))).collect();
            let mut ids: Vec<u32> = often(&scripts).into_iter().map(|s| s.get()).collect();
            ids.sort_unstable();
            ids
        };
        assert_eq!(of(&[4, 60, 1, 35]), [1, 3]);
        assert_eq!(of(&[5, 60, 1, 34]), [0, 1, 3]);
        assert_eq!(of(&[0, 7, 0]), [1]);
        assert_eq!(of(&[0, 0]), [] as [u32; 0]);
        assert_eq!(of(&[u64::MAX, u64::MAX]), [0, 1]);
    }
}

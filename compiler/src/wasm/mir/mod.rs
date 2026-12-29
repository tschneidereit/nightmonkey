//! The MIR tier's driver under `pipeline=mir` (`docs/MIR.md` §9): build a
//! MIR body for the script, compile its baseline body with the MIR body's
//! exit and throw pcs as resume targets, and lower the MIR into the
//! script's table entry, with the baseline body beside it.

pub(crate) mod abi;
pub mod build;
pub mod helpers;
pub(crate) mod inline;
pub mod lower;
pub mod outline;
pub mod policy;
pub(crate) mod stamp;

use std::collections::{BTreeMap, BTreeSet};

use crate::bytecode::Script;
use crate::ids::ScriptId;
use crate::wasm::baseline;
use crate::wasm::baseline::layout;
use crate::wasm::translate::{AtomTable, ExtraBody, Outcome, TranslateCtx};
use waffle::Module;

/// Whether MIR inlines calls (§5.5; in progress).
const INLINING: bool = true;

/// The most bytecode a script may have to be inlined (§5.5).
pub(crate) const INLINE_MAX_BYTECODE: usize = 500;

/// The most MIR instructions a function may have, inlined callees and
/// all.
pub(crate) const MAX_MIR_INSTS: usize = 60_000;

/// Whether `script` may be inlined into a MIR caller (§5.5): small, and
/// without the constructs an inline frame does not model. A property of
/// the script alone.
pub(crate) fn inline_eligible(ctx: &TranslateCtx, sid: ScriptId, script: &Script) -> bool {
    use crate::bytecode::TryNoteKind;
    INLINING
        && ctx.opts.pipeline == crate::options::Pipeline::Mir
        && script.addr != 0
        && script.bytecode.len() <= INLINE_MAX_BYTECODE
        && !script.is_generator_or_async
        // Mapped formals (write-through, aliasing): none with no formals.
        && !(script.has_mapped_args && script.nargs > 0)
        // No handler or close: `inline::splice` sends every throw straight
        // to the call site.
        && script.try_notes.iter().all(|t| t.kind == TryNoteKind::Loop)
        // A callee reading its actuals gets them all in its inline frame
        // (`InlineFrame::argc`), which its actuals ops read.
        && !(script.parser().opcodes().any(|op| op == crate::bytecode::JSOp::ArgumentsLength)
            && !baseline::layout::reads_actuals(script))
        && (!baseline::needs_env(script)
            || baseline::env_is_plain(ctx.source, script)
            // A field initializer makes its environment as its first op. A
            // direct `eval` could reach more of the frame than that.
            || (ctx.facts.init_fns.contains(&sid)
                && baseline::env_is_call_object(ctx.source, script)
                && !script.parser().opcodes().any(|op| {
                    use crate::bytecode::JSOp::{Eval, SpreadEval, StrictEval, StrictSpreadEval};
                    matches!(op, Eval | StrictEval | SpreadEval | StrictSpreadEval)
                })))
}

/// `--viz`: each MIR-compiled script's MIR text (each instruction marked
/// `;;@i<index> pc=<pc> s=<script>`) and its lowered body's text (each value
/// marked `;;@i<index>` with the instruction that emitted it), by script id,
/// for the translation loop's records.
pub static VIZ_TEXTS: std::sync::Mutex<std::collections::BTreeMap<u32, (String, String)>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

/// A script's MIR, built, optimized and verified: the front half of
/// [`translate_script`]. `diag` holds the diagnostic lines it produced, for
/// the serial back half to print in script order.
pub struct Prebuilt {
    pub heat: policy::Heat,
    built: Result<(crate::mir::Module, crate::mir::Func), String>,
    diag: Vec<String>,
    /// What the size cutoff did to the script, and about how many bytes that saves.
    pub verdict: policy::Verdict,
    pub saved: usize,
    /// The resumes of the script's baseline body that the MIR needs, and
    /// those of inlined callees' baseline bodies.
    pub resumes: BTreeSet<layout::ResumeWord>,
    pub inline_resumes: BTreeSet<(ScriptId, layout::ResumeWord)>,
}

/// Build, optimize and verify `script`'s MIR. Reads only the analysis: the
/// context and the analysis-time `names` (`build` never sees what codegen
/// interns), so scripts run it in parallel and in any order. A panic declines
/// the script.
pub fn prebuild(
    ctx: &TranslateCtx,
    names: &crate::ids::Names,
    sid: ScriptId,
    script: &Script,
    is_global: bool,
    cutoff: policy::Cutoff,
    heat: policy::Heat,
) -> Prebuilt {
    use policy::Verdict;
    let mut diag = vec![];
    let (mut verdict, mut saved) = (Verdict::Full, 0);
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        if ctx.known.never_ran(sid) {
            return Err(policy::NEVER_RAN.to_string());
        }
        let (mut mm, mut f) = build::build(ctx, names, sid, script, is_global, true)?;
        // Past a size, the body (at tens of bytes of wasm per instruction)
        // would approach wasm's function size limit: baseline alone.
        if f.insts.len() > MAX_MIR_INSTS {
            return Err("too large for MIR after inlining".to_string());
        }
        let full = policy::estimate(f.insts.len());
        if !cutoff.allows_inlining(heat, full) {
            let without = if f.inline_frames.is_empty() {
                None
            } else {
                Some(build::build(ctx, names, sid, script, is_global, false)?)
            };
            let plain = without.as_ref().map_or(full, |(_, f)| policy::estimate(f.insts.len()));
            verdict = cutoff.verdict(&policy::Sizes { heat, full, plain });
            match verdict {
                Verdict::Full => {}
                Verdict::NoInlining => {
                    saved = full - plain;
                    (mm, f) = without.unwrap();
                }
                Verdict::Baseline => {
                    saved = full;
                    return Err(policy::OVER_CUTOFF.to_string());
                }
            }
        }
        // Guard folding (§10.1). The builder guards locally at every use;
        // this merges them, and the validator checks the result.
        let folded = crate::mir::opt::optimize(&mm, &mut f);
        if ctx.opts.diagnostics.stats && folded > 0 {
            diag.push(format!("night: mir sid#{sid} folded {folded} guards"));
        }
        if let Err(es) = crate::mir::verify(&mm, &f) {
            let first = es.first().map(|e| e.to_string()).unwrap_or_default();
            if ctx.opts.diagnostics.mir {
                diag.push(format!(
                    "night: invalid MIR for sid#{sid}:\n{}",
                    crate::mir::print::print_func(&mm, &f)
                ));
            }
            return Err(format!(
                "BUG: invalid MIR ({} errors; {first})",
                es.len()
            ));
        }
        Ok((mm, f))
    }))
    .unwrap_or_else(|_| Err("BUG: panic".to_string()));
    let (resumes, inline_resumes) = match &built {
        Ok((_, f)) => {
            let uncaught = lower::uncaught_throws(f, script);
            (lower::resume_words(f, &uncaught), lower::inline_resume_words(f))
        }
        Err(_) => Default::default(),
    };
    Prebuilt { heat, built, diag, verdict, saved, resumes, inline_resumes }
}

/// Compile `script` as a MIR body plus its baseline body, from its
/// [`prebuild`]. `Ok(Err(reason))` is a decline: the caller falls back to
/// baseline alone. `resumes` has the resumes from [`Prebuilt`]s for every
/// script whose baseline body the MIR may resume.
#[allow(clippy::too_many_arguments)]
pub fn translate_script(
    ctx: &TranslateCtx,
    m: &mut Module,
    atoms: &mut AtomTable,
    sid: ScriptId,
    script: &Script,
    is_global: bool,
    pre: Prebuilt,
    resumes: &BTreeMap<ScriptId, layout::ResumeNumbers>,
) -> Result<Result<Outcome, String>, String> {
    for line in &pre.diag {
        crate::diag_line!("{line}");
    }
    let (mm, f) = match pre.built {
        Ok(x) => x,
        Err(reason) => return Ok(Err(reason)),
    };
    if ctx.opts.diagnostics.mir {
        crate::diag_line!("{}", crate::mir::print::print_func(&mm, &f));
    }
    let uncaught = lower::uncaught_throws(&f, script);
    let own_resumes = resumes.get(&sid).map_or(&[][..], |r| r.words());
    let onramps: Vec<(crate::ids::Pc, Vec<layout::ResumeWord>)> = f
        .roots
        .iter()
        .filter_map(|r| match r.kind {
            crate::mir::func::RootKind::Onramp(pc) => {
                Some((pc, lower::resume_words_from(&f, r.block, &uncaught)))
            }
            _ => None,
        })
        .collect();
    let base =
        match baseline::build_body(ctx, m, atoms, sid, script, is_global, own_resumes, &onramps)? {
            Ok(b) => b,
            Err(reason) => return Ok(Err(format!("baseline declined: {reason}"))),
        };
    // A generator's baseline body is also entered at yields without a MIR root.
    let base = if own_resumes.is_empty() && !script.is_generator_or_async {
        if ctx.opts.diagnostics.stats {
            crate::diag_line!("night: baseline body sid#{sid} is never entered");
        }
        baseline::unreachable_body(ctx, m)
    } else {
        base
    };
    let gname_bids = mm
        .atoms
        .iter()
        .filter_map(|(a, s)| {
            let n = atoms.names.lookup(s.chars())?;
            Some((a, *ctx.syn_gnames.get(&n)?))
        })
        .collect();
    let add_preds = mm
        .atoms
        .iter()
        .filter_map(|(a, s)| {
            let n = atoms.names.lookup(s.chars())?;
            let pairs = ctx.layout_addpred_in.get(&n)?;
            // Capped: an over-full list only costs the helper.
            let pairs = if pairs.len() <= 16 {
                pairs.iter().map(|p| (p.key.get(), p.offset)).collect()
            } else {
                lower::UNKNOWN_ADD_PREDS.to_vec()
            };
            Some((a, pairs))
        })
        .collect();
    let gname_fused = mm
        .atoms
        .iter()
        .filter_map(|(a, s)| {
            let n = atoms.names.lookup(s.chars())?;
            Some((a, *ctx.fused_gnames.get(&n)?))
        })
        .collect();
    let mut lowered = match lower::lower(
        m,
        ctx.helpers,
        &mm,
        atoms,
        &f,
        baseline::layout::FrameLayout::of(script),
        lower::LowerOpts {
            host: ctx.source.host,
            stress: ctx.opts.mir_stress,
            cold_exits: ctx.opts.cold_blocks == crate::options::ColdBlocks::Exit,
            exit_census: ctx.opts.instrument.mir_exits,
            block_census: ctx.opts.instrument.blocks,
            root_census: ctx.opts.instrument.roots,
            value_census: ctx.opts.instrument.values,
            viz: ctx.opts.diagnostics.viz.is_some(),
            strict: script.strict,
            typed_arrays: ctx.facts.typed_arrays,
            plain_env: baseline::needs_env(script) && baseline::env_is_plain(ctx.source, script),
            own_env: baseline::needs_env(script) && !baseline::env_is_plain(ctx.source, script),
            forward_resume: inline_eligible(ctx, sid, script),
            regexp_builtin: crate::wasm::regexp_builtin_kind(ctx.source, sid),
            is_gen: script.is_generator_or_async,
            uncaught,
            cold: matches!(pre.heat, policy::Heat::Called | policy::Heat::Cold),
            often: pre.heat == policy::Heat::Often,
            hot_ctors: std::iter::once(sid)
                .chain(f.inline_frames.iter().map(|fr| fr.script))
                .zip(0..)
                .filter(|(s, _)| pre.heat == policy::Heat::Loop && ctx.stamp_ctors_in.contains_key(s))
                .map(|(_, frame)| frame)
                .collect(),
            mapped_formals: script.has_mapped_args && script.nargs > 0,
            inline_layouts: f
                .inline_frames
                .iter()
                .map(|fr| match ctx.source.object(crate::source::SourceObjectId::new(fr.script.get())) {
                    crate::source::SourceObject::Script(ks) => baseline::layout::FrameLayout::of(ks),
                    _ => unreachable!("an inline frame's callee is a script"),
                })
                .collect(),
        },
        gname_bids,
        ctx.lexical_gnames,
        ctx.path_roots,
        gname_fused,
        add_preds,
        resumes,
    ) {
        Ok(l) => l,
        Err(reason) => return Ok(Err(reason)),
    };
    let max_size = ctx.opts.body_size_limit();
    let size = crate::wasm::wasm_size_bound(&lowered.body, lowered.num_patches(), max_size)?;
    if size > max_size {
        return Ok(Err(format!("body too large for Wasm ({size} bytes)")));
    }
    // A lowering bug (a value used where its definition does not
    // dominate) shows here, not at module serialization.
    if ctx.opts.strict_coverage || ctx.opts.mir_stress > 0 {
        if let Err(e) = lowered.body.validate() {
            return Err(format!("mir: sid#{sid}: lowered body is not valid SSA: {e}"));
        }
    }
    let params: usize = lowered.body.blocks.values().map(|b| b.params.len()).sum();
    let edge_args: usize = lowered
        .body
        .blocks
        .values()
        .map(|b| {
            let mut n = 0;
            b.terminator.visit_targets(|t| n += t.args.len());
            n
        })
        .sum();
    if ctx.opts.diagnostics.stats {
        crate::diag_line!(
            "night: mir body sid#{sid} blocks {} values {} bytecode {} params {params} edge_args {edge_args} roots {} inlined {} insts {}",
            lowered.body.blocks.len(),
            lowered.body.values.len(),
            script.bytecode.len(),
            f.roots.len(),
            f.inline_frames.len(),
            f.insts.len()
        );
    }
    if ctx.opts.diagnostics.opsize {
        for (op, (n, vals)) in &lowered.opsize {
            crate::diag_line!("night: mir opsize sid#{sid} {op} n {n} values {vals}");
        }
    }
    if let Some(waffle_text) = lowered.viz_text.take() {
        // Each instruction marked with its index, and the bytecode op it
        // was built for (pc -1: none) in its frame's script.
        let mir_text = crate::mir::print::print_func_with(&mm, &f, &|i| {
            let fr = f.inst_frame[i] as usize;
            let s = if fr == 0 { f.script } else { f.inline_frames[fr - 1].script };
            let pc = i64::from(f.inst_pc[i]) - 1;
            format!(" ;;@i{} pc={pc} s={s}", crate::mir::entity::EntityRef::index(i))
        });
        VIZ_TEXTS.lock().unwrap().insert(sid.get(), (mir_text, waffle_text));
    }
    Ok(Ok(Outcome::Compiled {
        sig: ctx.helpers.night_abi_sig2,
        body: lowered.body,
        likely_patches: lowered.likely_patches,
        call_cell_patches: lowered.call_cell_patches,
        alloc_cell_patches: lowered.alloc_cell_patches,
        iof_cell_patches: lowered.iof_cell_patches,
        construct_cell_patches: lowered.construct_cell_patches,
        counter_patches: vec![],
        descriptor_patches: lowered.descriptor_patches,
        intrinsic_cell_patches: lowered.intrinsic_cell_patches,
        prop_ic_patches: lowered.prop_ic_patches,
        body_off_patches: lowered.body_off_patches,
        ctor_nslots_patches: vec![],
        extra_bodies: vec![ExtraBody {
            sig: base.sig,
            body: base.body,
            body_off_patches: base.body_off_patches,
            main_call_patches: base.main_calls,
            prop_ic_patches: base.prop_ic_patches,
            onramps,
        }],
        extra_call_patches: lowered.baseline_calls.into_iter().map(|v| (v, 0)).collect(),
    }))
}

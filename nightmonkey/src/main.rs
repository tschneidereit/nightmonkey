//! nightmonkey: the external AOT snapshot transform. Reads a wizer snapshot
//! of a SpiderMonkey-in-wasm embedding whose init registered its script
//! roots (JS::NightRegisterRoot), compiles the registered script graph with
//! the night_compiler translator against the snapshot's own exported night_runtime_*
//! helpers, appends the compiled bodies to the module, patches each
//! compiled script's nightFuncIndex_ in the memory image, claims fresh memory
//! for the cell regions and serialized side tables, records everything in
//! the registration block's region table, and re-serializes the module.
//! After resume, JS::NightActivate installs the runtime environment and
//! dispatch begins.

mod finder;
mod image;
mod output;
mod strip;
#[cfg(all(feature = "wizen", unix))]
mod wizen;

use anyhow::{anyhow, bail, Context, Result};
use night_compiler::env_regions::RegionWords;
use night_compiler::source::Source;
use night_compiler::wasm::{
    build_call_classify_helper, build_elem_append_helper, find_export_func, find_indirect_table,
    layout_env, patch_const, resolve_helpers, serialize_atom_table, serialize_fuse_table,
    serialize_global_binding_table, serialize_layout_table, serialize_regex_table, translate,
    translate_all, HelperPrebuilt, TranslateOut,
};
use night_compiler::Options;
use night_snapshot::registration::{OFF_COMPILED, OFF_REGION_TABLE, OFF_TOOL_VERSION};
use night_snapshot::{walk, walk_compile_input, Field, Registration, SliceMem};
use std::path::PathBuf;
use waffle::{
    FrontendOptions, FuncDecl, FunctionBody, Module, Operator, SignatureData, Type, ValueDef,
};

const TOOL_VERSION: u32 = 1;

struct Args {
    input: PathBuf,
    output: Option<PathBuf>,
    #[cfg(all(feature = "wizen", unix))]
    shell: Option<PathBuf>,
    #[cfg(all(feature = "wizen", unix))]
    keep_snapshot: Option<PathBuf>,
    #[cfg(all(feature = "wizen", unix))]
    source: Option<wizen::SourceText>,
    keep_names: bool,
    dump_graph: bool,
    opts: Options,
}

#[cfg(all(feature = "wizen", unix))]
const INPUT_USAGE: &str = "  <input>   a .js program (needs --shell), or a pre-made wizer snapshot

Input
  --shell <path>           the wasm JS shell to wizen the program into;
                           required for a .js input
  --keep-snapshot <path>   also write the intermediate wizer snapshot here
  --source <s>             the program's source text in the module, for
                           Function.prototype.toString: compressed (default),
                           plain, or none (functions print as native ones)
";

#[cfg(not(all(feature = "wizen", unix)))]
const INPUT_USAGE: &str = "  <input>   a pre-made wizer snapshot (.wasm)\n";

fn usage() -> String {
    format!(
        "\
usage: nightmonkey [options] <input> -o <output>

{INPUT_USAGE}

Output
  -o <path>                the compiled module
  --keep-names             keep the name and DWARF sections (stripped by default)

Compilation
  --pipeline <p>           which tiers compile scripts: mir (default; MIR
                           over baseline) or baseline (baseline only); a
                           script no tier takes is interpreted
  --strict-coverage        fail if any script ends up interpreted for a
                           reason other than ForceInterpreter
  --mir-stress <n>         fail every n-th MIR guard as well (exit testing)
  --max-body-bytes <n>     the largest body to emit (default: the limit that
                           engines implement); scripts over it lose their
                           MIR body, then inline fast paths until they fit
  --mir-cutoff <n>         the largest MIR body in bytes (default 200000), 8
                           times as much for scripts with loops and those
                           called from loops; larger scripts are compiled
                           without inlining or get a baseline body only
  --small-mir-bytes <n>    programs whose MIR bodies take at most this many
                           bytes have no cutoff (default 8000000)
  --max-mir-bytes <n>      about how many bytes the MIR bodies may take in all
                           (default 512000000); the cutoff is lower if they
                           would take more

Profiles (docs/PROFILE.md)
  --profile-generate       count how often each basic block runs. The program
                           appends a profile to the file named by the
                           environment variable NIGHT_PROFILE, or writes it to
                           stderr. Compiles baseline bodies only
  --profile-use <file>     compile for the code that ran by this profile;
                           several profiles add up
  --cold-functions <c>     functions that never ran by the profile get a
                           baseline body only (baseline, the default), one
                           without inline fast paths (compact) or aren't
                           compiled (interpreted)
  --cold-blocks <c>        basic blocks that never ran by the profile are
                           compiled in MIR bodies like others (compiled, the
                           default) or exit to the baseline body (exit)
  --profile-random <n>     use a profile made up from seed n (testing)

Diagnostics
  --stats                  report phase timings and counts
  --dump-opsize            per-op emitted-IR census (static code size)
  --trace-cell <c>         trace every raise into one analysis cell,
                           arg:<sid>:<n> or local:<sid>:<n>
  --trace-field <name>     trace every heap read/write of one property name
  --verify-fixpoint        re-evaluate every constraint after the analysis
                           fixpoint and report cells that still grow
  --trace-site <sid>:<pc>  trace the per-context evaluation of one read site
  --dump-propgap           per-site census of why a property access got no
                           class-fact row (the coverage half of code size)
  --dump-tiers             per-script tier coverage (the tier that compiled
                           it, or interp, and every decline) and a summary
  --dump-mir               print each MIR body (and an invalid one in full)
  --dump-facts <path>      write the analysis fact tables to <path>
  --viz <path>             write the visualizer's records (bytecode, MIR,
                           waffle IR, and their links) to <path>; see
                           tools/viz.py
  --dump-graph             print the walked script graph and exit

Instrumentation (CHANGES the generated code; never on in production)
  --mir-exit-census        emit night_runtime_census calls at every MIR
                           exit: per-exit take counts, dumped at exit
  --block-census           emit night_runtime_census calls at the head of
                           every MIR block: executed blocks, dumped at exit
  --guard-census           bucket the dense-append helper's misses by
                           reason, dumped at exit
  --root-census            emit night_runtime_census calls at every rooting
                           site that stores (GC calls, edges, retain
                           flushes): executed rooting stores by site
  -h, --help               print this message
"
    )
}

fn parse_args() -> Result<Args> {
    let mut input = None;
    let mut output = None;
    #[cfg(all(feature = "wizen", unix))]
    let mut shell = None;
    #[cfg(all(feature = "wizen", unix))]
    let mut keep_snapshot = None;
    #[cfg(all(feature = "wizen", unix))]
    let mut source = None;
    let mut keep_names = false;
    let mut dump_graph = false;
    let mut opts = Options::default();
    let mut it = std::env::args().skip(1);
    fn val(it: &mut impl Iterator<Item = String>, flag: &str) -> Result<String> {
        it.next()
            .with_context(|| format!("{flag} needs an argument"))
    }
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                std::process::exit(0);
            }
            "-o" => output = Some(PathBuf::from(val(&mut it, "-o")?)),
            #[cfg(all(feature = "wizen", unix))]
            "--shell" => shell = Some(PathBuf::from(val(&mut it, "--shell")?)),
            #[cfg(all(feature = "wizen", unix))]
            "--keep-snapshot" => {
                keep_snapshot = Some(PathBuf::from(val(&mut it, "--keep-snapshot")?))
            }
            #[cfg(all(feature = "wizen", unix))]
            "--source" => {
                source = Some(match val(&mut it, "--source")?.as_str() {
                    "compressed" => wizen::SourceText::Compressed,
                    "plain" => wizen::SourceText::Plain,
                    "none" => wizen::SourceText::None,
                    s => bail!("--source is compressed, plain or none, not `{s}`"),
                })
            }
            "--keep-names" => keep_names = true,
            "--dump-graph" => dump_graph = true,
            _ if opts
                .apply_flag(&a, &mut || it.next())
                .map_err(anyhow::Error::msg)? => {}
            _ if a.starts_with('-') && a != "-" => {
                bail!("unknown option `{a}`\n\n{}", usage())
            }
            _ if input.is_none() => input = Some(PathBuf::from(a)),
            _ => bail!("unexpected argument `{a}`\n\n{}", usage()),
        }
    }
    let Some(input) = input else {
        bail!("no input\n\n{}", usage());
    };
    Ok(Args {
        input,
        output,
        #[cfg(all(feature = "wizen", unix))]
        shell,
        #[cfg(all(feature = "wizen", unix))]
        keep_snapshot,
        #[cfg(all(feature = "wizen", unix))]
        source,
        keep_names,
        dump_graph,
        opts,
    })
}

fn main() -> Result<()> {
    // Rayon workers run MIR's per-script front half and waffle's backend,
    // both recursive over nested code: give them the main thread's stack
    // budget rather than the 2 MiB default. First thing, before wizer's
    // wasmtime can build the global pool.
    let _ = rayon::ThreadPoolBuilder::new()
        .stack_size(64 << 20)
        .build_global();
    let args = parse_args()?;
    let opts = args.opts;
    let stats = opts.diagnostics.stats;
    let t0 = std::time::Instant::now();
    let input = args.input.display().to_string();
    let bytes = std::fs::read(&args.input).with_context(|| format!("reading {input}"))?;
    #[cfg(all(feature = "wizen", unix))]
    let mut bytes = bytes;
    if !bytes.starts_with(b"\0asm") {
        #[cfg(all(feature = "wizen", unix))]
        {
            let shell = args
                .shell
                .as_deref()
                .context("--shell <wasm> is required when the input is a program")?;
            bytes = wizen::wizen(shell, &args.input, args.source.unwrap_or(wizen::SourceText::Compressed))
                .with_context(|| format!("wizening {input} against {}", shell.display()))?;
            if stats {
                eprintln!("nightmonkey: [time] wizen {}ms", t0.elapsed().as_millis());
            }
        }
        #[cfg(not(all(feature = "wizen", unix)))]
        bail!("this nightmonkey build accepts only an existing wizer snapshot (.wasm)");
    } else {
        #[cfg(all(feature = "wizen", unix))]
        if args.source.is_some() {
            bail!("--source needs a program as input: a snapshot has its source text already");
        }
    }
    #[cfg(all(feature = "wizen", unix))]
    if let Some(path) = &args.keep_snapshot {
        std::fs::write(path, &bytes).with_context(|| format!("writing {}", path.display()))?;
    }
    let t = std::time::Instant::now();
    let mut m = Module::from_wasm_bytes(&bytes, &FrontendOptions::default())
        .map_err(|e| anyhow!("parse snapshot module: {e}"))?;
    if stats {
        eprintln!("nightmonkey: [time] parse {}ms", t.elapsed().as_millis());
    }

    let t = std::time::Instant::now();
    let mut img = image::build_image(&m)?;
    let reg_addr = finder::find_global_data_by_exported_func(&m, "night.registration")
        .context("no night.registration exported constant accessor")?;
    let reg = {
        let mem = SliceMem(&img.bytes);
        Registration::read(&mem, reg_addr)?
    };
    if reg.compiled != 0 {
        bail!("snapshot is already transformed (compiled flag set)");
    }

    if args.dump_graph {
        // Walk the registered roots only (matching night-snapshot-dump's
        // wasmtime-instantiated walk) and print the shared graph dump.
        let mem = SliceMem(&img.bytes);
        let out = walk(&mem, &reg)?;
        print!(
            "{}",
            night_compiler::source::dump::dump(&out.source, out.root_ids[0])
        );
        return Ok(());
    }
    let output = args.output.context("-o <out.wasm> is required")?;

    // Walk the user roots plus the engine-recorded self-hosted roots.
    let mut wreg = reg;
    let n_regex = wreg.regex_programs.len();
    let walk_out = {
        let mem = SliceMem(&img.bytes);
        walk_compile_input(&mem, &mut wreg)?
    };
    let source: Source = walk_out.source;
    let root_id = walk_out.root_ids[0];
    if stats {
        eprintln!(
            "nightmonkey: walked {} objects ({} rootless scripts, {} selfhosted roots, \
             {} regex programs), image+walk {}ms",
            source.objects.len(),
            walk_out.n_rootless,
            wreg.selfhosted.len(),
            n_regex,
            t.elapsed().as_millis()
        );
    }

    // Production environment: memory regions claimed past the snapshot's
    // current memory end; helpers resolved as the snapshot's own night_runtime_*
    // exports; compiled bodies placed in the exported funcref table.
    let mem_id = m
        .memories
        .iter()
        .next()
        .ok_or_else(|| anyhow!("module has no memory"))?;
    let fixed_base = u32::try_from(img.len()).context("snapshot memory exceeds 32 bits")?;
    let t = std::time::Instant::now();
    let mut env = layout_env(&source, root_id, fixed_base, &opts).map_err(|e| anyhow!(e))?;
    if stats {
        eprintln!(
            "nightmonkey: [time] layout_env {}ms",
            t.elapsed().as_millis()
        );
    }

    let night_abi_sig = m.signatures.push(SignatureData {
        params: vec![
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I64,
        ],
        returns: vec![Type::I32],
    });
    let indirect_table = find_indirect_table(&m).map_err(|e| anyhow!(e))?;
    let direct_call_stub = {
        let mut body = FunctionBody::new(&m, night_abi_sig);
        let entry = body.entry;
        let i32_ty = body.single_type_list(Type::I32);
        let one = body.add_value(ValueDef::Operator(
            Operator::I32Const { value: 1 },
            Default::default(),
            i32_ty,
        ));
        body.append_to_block(entry, one);
        body.set_terminator(entry, waffle::Terminator::Return { values: vec![one] });
        m.funcs.push(FuncDecl::Body(
            night_abi_sig,
            "night_direct_stub".to_string(),
            body,
        ))
    };
    let (ta_get_poly, ta_set_poly) =
        translate::build_ta_poly_helpers(&mut m, mem_id, env.ta_class_base);
    let ic_get_poly = translate::build_ic_get_helper(&mut m, mem_id, env.mega_get_base, env.strlit_slot);
    let ic_set_cold =
        night_compiler::wasm::build_ic_set_cold_helper(&mut m, mem_id, env.mega_set_base);
    let (elem_mega_get, elem_mega_set_probe) = night_compiler::wasm::build_elem_mega_helpers(
        &mut m,
        mem_id,
        env.mega_get_base,
        env.mega_set_base,
        env.strlit_slot,
    );
    let call_classify = build_call_classify_helper(&mut m, mem_id, env.fn_class_slot, false);
    let construct_classify = build_call_classify_helper(&mut m, mem_id, env.fn_class_slot, true);
    let elem_append_check = build_elem_append_helper(
        &mut m,
        mem_id,
        env.append_cache_base,
        opts.instrument.guards,
    );
    let night_abi_sig2 = m.signatures.push(SignatureData {
        params: vec![
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I64,
        ],
        returns: vec![Type::I32, Type::I32],
    });
    let direct_call_stub2 = {
        let mut body = FunctionBody::new(&m, night_abi_sig2);
        let entry = body.entry;
        let i32_ty = body.single_type_list(Type::I32);
        let one = body.add_value(ValueDef::Operator(
            Operator::I32Const { value: 1 },
            Default::default(),
            i32_ty,
        ));
        body.append_to_block(entry, one);
        let zero = body.add_value(ValueDef::Operator(
            Operator::I32Const { value: 0 },
            Default::default(),
            i32_ty,
        ));
        body.append_to_block(entry, zero);
        body.set_terminator(
            entry,
            waffle::Terminator::Return {
                values: vec![one, zero],
            },
        );
        m.funcs.push(FuncDecl::Body(
            night_abi_sig2,
            "night_direct_stub2".to_string(),
            body,
        ))
    };
    // A whole module: the functypes of natives and regex matchers, structurally.
    let native_sig = m.signatures.push(waffle::SignatureData {
        params: vec![waffle::Type::I32; 3],
        returns: vec![waffle::Type::I32],
    });
    let regex_matcher_sig = m.signatures.push(waffle::SignatureData {
        params: vec![waffle::Type::I32; 6],
        returns: vec![waffle::Type::I32],
    });
    let helpers = resolve_helpers(
        &mut m,
        &mut |m, name| find_export_func(m, name),
        HelperPrebuilt {
            mem: mem_id,
            ta_get_poly,
            ta_set_poly,
            ic_get_poly,
            ic_set_cold,
            elem_mega_get,
            elem_mega_set_probe,
            call_classify,
            construct_classify,
            elem_append_check,
            night_abi_sig,
            indirect_table,
            direct_call_stub,
            night_abi_sig2,
            direct_call_stub2,
            regex_matcher_sig,
            native_sig,
        },
        env.helper_bases(),

    )
    .map_err(|e| anyhow!(e))?;

    // Snapshot-object stamping candidates: an image object whose
    // oracle-certified slot-exact property list matches a layout row
    // EXACTLY gets the SLOTS-carrying word patched into the image below, and
    // so does one that starts with the row of its constructor.
    // This is the population born at wizer init (statics, module-setup
    // singletons), where no compiled ctor ever runs -- without the patch
    // it stays "receiver never stamped" for the whole run.
    let mut snapshot_stamps_short = 0usize;
    let snapshot_stamps: Vec<(u32, u32)> = {
        use night_compiler::source::{ObjectKind, SourceObject};
        let names = &env.facts.names;
        let mut row_of: std::collections::HashMap<Vec<Vec<u16>>, u32> =
            std::collections::HashMap::new();
        // Per layout, the longest row extending it (the clump's extension
        // bound, as `serialize_layout_table` computes it).
        let ext_len: Vec<usize> = env
            .layout_ctors
            .iter()
            .map(|key| {
                let fields = &env.likely_class_layouts[key];
                env.layout_ctors
                    .iter()
                    .map(|e| &env.likely_class_layouts[e])
                    .filter(|ef| ef.len() >= fields.len() && ef[..fields.len()] == fields[..])
                    .map(Vec::len)
                    .max()
                    .unwrap_or(fields.len())
            })
            .collect();
        for (lid, key) in env.layout_ctors.iter().enumerate() {
            let fields = &env.likely_class_layouts[key];
            if fields.is_empty() || fields.len() > 16 {
                continue;
            }
            let chars: Vec<Vec<u16>> = fields
                .iter()
                .map(|&n| names.get(n).chars().to_vec())
                .collect();
            // A field list two rows share names no row by itself: the
            // object's constructor decides (below), or nothing does.
            row_of
                .entry(chars)
                .and_modify(|r| *r = u32::MAX)
                .or_insert(u32::try_from(lid).unwrap());
        }
        // A prototype object -> the layout row of the constructor whose
        // `prototype` it is (`ctor_stamps`): a layout key names a class,
        // and objects of two classes can carry the same field list.
        let lid_of_key: std::collections::HashMap<_, u32> = env
            .layout_ctors
            .iter()
            .enumerate()
            .map(|(lid, &k)| (k, u32::try_from(lid).unwrap()))
            .collect();
        let mut row_of_proto: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
        for o in &source.objects {
            let SourceObject::Object(od) = o else {
                continue;
            };
            let Some(sc) = od.script else { continue };
            let Some(&key) = env.facts.ctor_stamps.get(&night_compiler::ids::ScriptId::new(sc.id())) else {
                continue;
            };
            let Some(&lid) = lid_of_key.get(&key) else { continue };
            for &(nid, vid) in &od.properties {
                if matches!(source.object(nid), SourceObject::String(st) if st.chars() == "prototype".encode_utf16().collect::<Vec<u16>>().as_slice())
                {
                    row_of_proto.insert(vid.id(), lid);
                }
            }
        }
        let global = source.global_object.map(|g| g.id());
        let mut out = Vec::new();
        for (i, o) in source.objects.iter().enumerate() {
            let SourceObject::Object(od) = o else {
                continue;
            };
            if od.non_native
                || od.kind != ObjectKind::Plain
                || od.exact_prefix == 0
                || Some(i as u32) == global
            {
                continue;
            }
            let prefix = od.exact_prefix.min(16) as usize;
            let exact = od.slots_exact && od.properties.len() == prefix;
            let mut chars = Vec::with_capacity(prefix);
            let mut ok = true;
            for &(nid, _) in &od.properties[..prefix] {
                let private = match source.object(nid) {
                    SourceObject::String(s) => {
                        chars.push(s.chars().to_vec());
                        continue;
                    }
                    SourceObject::Symbol(addr) => env.facts.private_names.of_symbol(*addr),
                    _ => None,
                };
                let Some(name) = private else {
                    ok = false;
                    break;
                };
                chars.push(names.get(name).chars().to_vec());
            }
            if !ok {
                continue;
            }
            let by_proto = od.proto.and_then(|p| row_of_proto.get(&p.id())).copied();
            let row_chars = |lid: u32| -> Vec<Vec<u16>> {
                env.likely_class_layouts[&env.layout_ctors[lid as usize]]
                    .iter()
                    .map(|&n| names.get(n).chars().to_vec())
                    .collect()
            };
            let lid = match by_proto {
                Some(lid) => {
                    // The longest row of the constructor's clump (a row
                    // extending the constructor's: a two-phase or filled
                    // object) that the object starts with.
                    let base = row_chars(lid);
                    if base.is_empty() || !chars.starts_with(&base) {
                        continue;
                    }
                    let longer = (base.len() + 1..=chars.len()).rev();
                    longer
                        .filter_map(|n| row_of.get(&chars[..n]).copied())
                        .find(|&ext| ext != u32::MAX)
                        .unwrap_or(lid)
                }
                None => match row_of.get(&chars) {
                    Some(&lid) if lid != u32::MAX && exact => lid,
                    _ => continue,
                },
            };
            let more = !exact || row_chars(lid).len() < chars.len();
            let Some(&addr) = walk_out.object_addr.get(&(i as u32)) else {
                continue;
            };
            // An image object was allocated by the interpreter's own
            // sizing (the ctor body's property-count estimate, which a
            // delegating ctor leaves at zero), never by the compiled
            // construct path that reserves the full row: an object whose
            // fixed slots cannot hold its clump's longest extension can
            // never advance past its prefix key.
            let shape = img.read_u32(addr + night_compiler::wasm::stamp::SHAPE_OFFSET)?;
            let flags =
                img.read_u32(shape + night_compiler::wasm::stamp::SHAPE_IMMUTABLE_FLAGS_OFFSET)?;
            let nfixed = (flags >> night_compiler::wasm::stamp::SHAPE_FIXED_SLOTS_SHIFT)
                & night_compiler::wasm::stamp::SHAPE_FIXED_SLOTS_MASK_BITS;
            if (nfixed as usize) < ext_len[lid as usize] {
                snapshot_stamps_short += 1;
            }
            // TYPES (MIR.md §4.6, the any-type meaning of the MIR and
            // baseline tiers): the image holds every field's value, so the stamp can check
            // each against its layout's predicted type exactly, as a
            // conforming store would keep the bit.
            let key = env.layout_ctors[lid as usize];
            let mut types = false;
            if let Some(claims) = env.layout_field_types_tx.get(&key.stamp()) {
                types = claims.values().any(|c| !c.is_none());
                let fields = &env.likely_class_layouts[&key];
                for (slot, (&(_, vid), n)) in (0..).zip(od.properties.iter().zip(fields)) {
                    if let Some(&c) = claims.get(n).filter(|c| !c.is_none()) {
                        let value = addr + night_compiler::wasm::stamp::FIXED_SLOTS_BASE + 8 * slot;
                        types &= value_conforms(&source, vid, img.read_u32(value + 4)?, c);
                    }
                }
            }
            let types = if types { night_compiler::wasm::stamp::TYPES } else { 0 };
            // CLOSED: its properties are exactly the row's, of a layout that
            // may be.
            let closed = if more {
                night_compiler::wasm::stamp::ADV_INELIGIBLE
            } else if env.closed_layouts_tx.contains(&lid) {
                night_compiler::wasm::stamp::CLOSED
            } else {
                0
            };
            out.push((addr, (lid + 1) | night_compiler::wasm::stamp::SLOTS | types | closed));
        }
        out
    };

    let t = std::time::Instant::now();
    // The string table moves from the analysis output to the translator here.
    let names = std::mem::take(&mut env.facts.names);
    let out = translate_all(
        &mut m,
        &source,
        root_id,
        &opts,
        helpers,
        &env,
        names,
        mem_id,
        &mut |_| false,
        &mut |_, _| {},
        &mut |_, _, _| Ok(env.prop_ic_base),
    )
    .map_err(|e| anyhow!(e))?;
    if stats {
        eprintln!(
            "nightmonkey: [time] translate_all {}ms",
            t.elapsed().as_millis()
        );
    }
    let TranslateOut {
        mut atoms,
        sid_to_index,
        counter_patches,
        descriptor_patches,
        mut encoded,
        regex_entries,
        prop_ic_base,
        prop_ic_size,
        call_cells_base,
        call_cells_size,
        alloc_cells_base,
        alloc_cells_size,
        intrinsic_cells_base,
        intrinsic_cells_size,
        ctor_nslots_base,
        ctor_nslots_size,
        ctor_allocs,
        ..
    } = out;

    // The table gained the compiled bodies; keep any maximum valid.
    {
        let t = &mut m.tables[indirect_table];
        if let Some(max) = t.max {
            if max < t.initial {
                t.max = Some(t.initial);
            }
        }
    }

    // Serialize the side tables (same order as the production merge: the
    // layout table interns its atoms before the atom table serializes).
    let layout_bytes = serialize_layout_table(&env, &mut atoms);
    for (name, _) in &env.fused_list {
        atoms.intern(*name);
    }
    let atom_bytes = serialize_atom_table(&env, &mut atoms);
    let gbind_bytes =
        serialize_global_binding_table(&atoms.names, &env.syn_gname_names, &env.binding_preds);
    let fuse_bytes = serialize_fuse_table(&env, &mut atoms);
    let regex_bytes = serialize_regex_table(&regex_entries);

    // Claim memory after the cell regions for the serialized tables, the
    // profile's counters and the descriptors. Everything else in the claimed range stays zero
    // (== unarmed cells), so it needs no data segments.
    let mut cursor = u32::try_from(ctor_nslots_base + ctor_nslots_size)
        .context("cell regions exceed 32 bits")?;
    let place = |len: usize, align: u32, cursor: &mut u32| -> u32 {
        let base = cursor.next_multiple_of(align);
        *cursor = base + u32::try_from(len).unwrap();
        base
    };
    let atom_addr = place(atom_bytes.len(), 4, &mut cursor);
    let gbind_addr = place(gbind_bytes.len(), 4, &mut cursor);
    let layout_addr = place(layout_bytes.len(), 4, &mut cursor);
    let fuse_addr = place(fuse_bytes.len(), 4, &mut cursor);
    let regex_addr = place(regex_bytes.len(), 4, &mut cursor);
    let profile_addr = place(atoms.profile.bytes().len(), 4, &mut cursor);
    let counters_addr = place(atoms.counters_size(), 8, &mut cursor);
    let descriptors_addr = place(atoms.descriptor_bytes().len(), 4, &mut cursor);
    img.extend_to(cursor as usize);
    img.write_bytes(atom_addr, &atom_bytes)?;
    img.write_bytes(gbind_addr, &gbind_bytes)?;
    img.write_bytes(layout_addr, &layout_bytes)?;
    img.write_bytes(fuse_addr, &fuse_bytes)?;
    img.write_bytes(regex_addr, &regex_bytes)?;
    img.write_bytes(profile_addr, atoms.profile.bytes())?;
    img.write_bytes(descriptors_addr, atoms.descriptor_bytes())?;
    patch_const(&mut encoded, counter_patches, counters_addr, translate::COUNTER_BYTES);
    patch_const(&mut encoded, descriptor_patches, descriptors_addr, 1);
    encoded.finish(&mut m);

    // Fill the region of what generic constructs allocate.
    let mut n_sized = 0usize;
    for (sid, &idx) in &sid_to_index {
        if let Some(entry) = ctor_allocs.get(&night_compiler::ids::ScriptId::new(*sid)) {
            img.write_bytes(
                u32::try_from(ctor_nslots_base).context("nslots base")? + 4 * idx,
                &entry.to_le_bytes(),
            )?;
            n_sized += 1;
        }
    }

    // Patch each compiled script's nightFuncIndex_ in the image.
    let night_func_index_off = wreg.layout.get(Field::baseScriptNightFuncIndex);
    let mut patched = 0usize;
    for (&sid, &index) in &sid_to_index {
        let Some(&script_addr) = walk_out.script_addr.get(&sid) else {
            eprintln!("nightmonkey: script source#{sid} has no heap address");
            continue;
        };
        img.write_u32(script_addr + night_func_index_off, index)?;
        patched += 1;
    }
    // Patch the snapshot-object stamps into the image.
    let mut stamped = 0usize;
    for &(addr, word) in &snapshot_stamps {
        img.write_u32(addr + night_compiler::wasm::stamp::WORD_OFFSET, word)?;
        stamped += 1;
    }
    if stats {
        eprintln!(
            "nightmonkey: {n_sized} ctor-nslots entries, {patched} scripts armed, \
             {stamped} snapshot objects stamped ({snapshot_stamps_short} with fewer fixed \
             slots than their clump's longest row, {} with TYPES)",
            snapshot_stamps
                .iter()
                .filter(|&&(_, w)| w & night_compiler::wasm::stamp::TYPES != 0)
                .count()
        );
    }

    // Region table: every word an absolute address or a length (this flow has
    // no descriptor-relative offsets). Field names and wire order come from
    // NIGHT_ENV_REGIONS in NightEnv.h via night-compiler's build.rs, so a
    // field added or removed there fails to compile here.
    let region_table = RegionWords {
        atomPtr: atom_addr,
        atomLen: u32::try_from(atom_bytes.len())?,
        gbindPtr: gbind_addr,
        gbindLen: u32::try_from(gbind_bytes.len())?,
        layoutPtr: layout_addr,
        layoutLen: u32::try_from(layout_bytes.len())?,
        fusePtr: fuse_addr,
        fuseLen: u32::try_from(fuse_bytes.len())?,
        regexPtr: regex_addr,
        regexLen: u32::try_from(regex_bytes.len())?,
        gslotsPtr: env.global_slots_base,
        propicPtr: u32::try_from(prop_ic_base)?,
        propicLen: u32::try_from(prop_ic_size)?,
        propicGenPtr: env.prop_ic_gen_base,
        layoutCellsPtr: env.this_cells_base,
        callCellsPtr: u32::try_from(call_cells_base)?,
        callCellsLen: u32::try_from(call_cells_size)?,
        allocCellsPtr: u32::try_from(alloc_cells_base)?,
        allocCellsLen: u32::try_from(alloc_cells_size)?,
        intrinsicCellsPtr: u32::try_from(intrinsic_cells_base)?,
        intrinsicCellsLen: u32::try_from(intrinsic_cells_size)?,
        fuseCellsPtr: env.gname_fuse_base,
        megaGetPtr: env.mega_get_base,
        megaSetPtr: env.mega_set_base,
        mathNativesPtr: env.math_natives_base,
        appendCachePtr: env.append_cache_base,
        accessorCachePtr: env.accessor_cache_base,
        methodCellsPtr: env.method_cells_base,
        methodCellsLen: env.method_cells_len,
        profilePtr: profile_addr,
        profileLen: u32::try_from(atoms.profile.bytes().len())?,
        countersPtr: counters_addr,
        ctorAllocsPtr: u32::try_from(ctor_nslots_base)?,
        ctorAllocsLen: u32::try_from(ctor_nslots_size)?,
    }
    .to_words();
    for (i, w) in region_table.iter().enumerate() {
        img.write_u32(reg_addr + OFF_REGION_TABLE + 4 * i as u32, *w)?;
    }
    img.write_u32(reg_addr + OFF_COMPILED, 1)?;
    img.write_u32(reg_addr + OFF_TOOL_VERSION, TOOL_VERSION)?;
    // Only this tool reads these tables.
    for (addr, len) in wreg.tables {
        img.clear(addr, len)?;
    }

    image::update(&mut m, &img);
    let t = std::time::Instant::now();
    let mut out_bytes = m
        .to_wasm_bytes()
        .map_err(|e| anyhow!("serialize transformed module: {e}"))?;
    output::join_elements(&mut out_bytes)?;
    let unstripped = out_bytes.len();
    if !args.keep_names {
        out_bytes = strip::strip(&out_bytes)?;
    }
    output::check(&out_bytes).context("the transformed module is invalid")?;
    if stats {
        eprintln!(
            "nightmonkey: [time] to_wasm_bytes {}ms (total {}ms)",
            t.elapsed().as_millis(),
            t0.elapsed().as_millis()
        );
    }
    let out_len = out_bytes.len();
    let output = output.display().to_string();
    std::fs::write(&output, out_bytes).with_context(|| format!("writing {output}"))?;
    if stats {
        eprintln!(
            "nightmonkey: wrote {output}, {out_len} bytes (stripped {}), \
             memory {} -> {} pages",
            unstripped - out_len,
            fixed_base as usize / waffle::WASM_PAGE,
            img.len() / waffle::WASM_PAGE
        );
    }
    Ok(())
}

/// Whether snapshot value `vid`, whose high word is `tag`, is of claimed type `c`. An object
/// conforms to the claim of a typed array if it is a typed array of that kind.
fn value_conforms(
    source: &night_compiler::source::Source,
    vid: night_compiler::source::SourceObjectId,
    tag: u32,
    c: night_compiler::facts::Claim,
) -> bool {
    use night_compiler::opsem::*;
    use night_compiler::source::{ObjectKind, Primitive, SourceObject};
    use night_compiler::wasm::stamp;
    let prim = |p: Prims| p.subset_of(c.prims());
    // A value that the walker leaves out: a `Map`, `Date` or other object that the
    // analysis has no model of, a rope, or a bigint.
    if vid.is_other() {
        return match tag {
            stamp::TAG_OBJECT => c.bits() & night_compiler::facts::Claim::OBJECT.bits() != 0 && c.ta_kind().is_none(),
            stamp::TAG_STRING => prim(PRIM_STRING),
            stamp::TAG_BIGINT => prim(PRIM_BIGINT),
            _ => false,
        };
    }
    match source.object(vid) {
        SourceObject::Primitive(Primitive::Undefined) => prim(PRIM_UNDEFINED),
        SourceObject::Primitive(Primitive::Null) => prim(PRIM_NULL),
        SourceObject::Primitive(Primitive::Boolean(_)) => prim(PRIM_BOOLEAN),
        SourceObject::Primitive(Primitive::Int32(_)) => prim(PRIM_INT32),
        SourceObject::Primitive(Primitive::Double(_)) => prim(PRIM_DOUBLE),
        SourceObject::String(_) => prim(PRIM_STRING),
        SourceObject::Symbol(_) => prim(PRIM_SYMBOL),
        SourceObject::Object(od) => {
            c.bits() & night_compiler::facts::Claim::OBJECT.bits() != 0
                && match c.ta_kind() {
                    None => true,
                    Some(k) => od.kind == ObjectKind::TypedArray(k.code()),
                }
        }
        SourceObject::Script(_) | SourceObject::Scope(_) => false,
    }
}

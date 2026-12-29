// Converts tests into units for corpus.py, which puts many units in one program. Runs in a native SpiderMonkey shell.
//
//   js convert.js <list> <outdir> <seed>
//
// Each line of <list> is `<id>\t<path>`. For each test, writes <outdir>/<id>.unit or prints `<id>\t<reason>` if the test can't be converted.
//
// A unit's top level runs before the snapshot. Its function `R__K__` runs after the snapshot and prints the results. corpus.py replaces
// `__K__` with the unit's number in the program. The first line is `//R <repeats> <mode> <path>`, with one of these modes:
//   body   the whole test is the body of a function
//   again  the test runs before the snapshot, and its statements run again after it
//   split  the first statements run before the snapshot and the others after it
"use strict";
const [listFile, outdir, seed] = scriptArgs;
let state;
function srand(s) { state = 2166136261; for (const c of String(s)) state = Math.imul(state ^ c.charCodeAt(0), 16777619); state >>>= 0; for (let i = 0; i < 5; i++) rnd(1); }
function rnd(n) { state = (Math.imul(state ^ (state >>> 15), 2246822519) + 0x9e3779b9) >>> 0; let x = state; x ^= x >>> 13; x = Math.imul(x, 3266489917) >>> 0; x ^= x >>> 16; return (x >>> 0) % n; }
const pick = a => a[rnd(a.length)];
const chance = p => rnd(1000) < p * 1000;

// Tests with results that depend on the shell, the time, the garbage collector or the JITs, and Unicode property escapes, which need ICU.
const BAD = new RegExp("Debugger|evalInFrame|evalcx|Worker|[wW]asm|WebAssembly|asm\\.js|use asm|\\binIon\\b|\\binJit\\b|getBacktrace|\\.stack\\b|lineNumber|" +
  "columnNumber|fileName|\\bcaller\\b|\\.arguments\\b|oomTest|stackTest|oom[A-Z]|[iI]nterrupt|\\btimeout\\b|\\bquit\\b|crash\\(|gczeal|gcparam|Date\\.now|new Date\\b(?!\\([^)])|" +
  "\\bDate\\(\\)|performance|Math\\.random|dateNow|\\bos\\.|\\bread(line)?\\(|snarf|import\\(|parseModule|registerModule|\\bdis(assemble)?\\(|trackedOpts|MetadataBuilder|" +
  "[lL]azif|WeakRef|FinalizationRegistry|finalizeCount|WeakMap|verifyprebarriers|startgc|gcslice|gcstate|abortgc|dumpHeap|byteSize|shapeOf|getAllocation|" +
  "setupPretenureTest|recursion|recurse|StackLimit|setTimeout|evalWithCache|offThread|enqueueJob|shortestPaths|findPath|getLastWarning|options\\(|cacheEntry|serialize|clone\\(|isRope|newRope|newDependent|" +
  "getSelfHostedValue|getSavedFrameCount|sleep|helperThread|stackPointerInfo|getMaxArgs|getJitCompilerOptions|streamstest|ReadableStream|makeFinalize|nukeCCW|nukeAllCCWs|isInStencilCache|" +
  "gcPreserveCode|setGC|mallocCounter|relazify|resetOOMFailure|entryPoints|timesAccessed|bailout|isSmallFunction|sharedMemory|SharedArray|Intl\\b|toLocale|toTemporal|Temporal|" +
  "monitorType|nurseryStrings|inNursery|minorgc\\(\\)\\.|getErrorNotes|displayName|decompile|allocationMarker|settlePromiseNow|setPromise|getBuildConfiguration|scriptPath|" +
  "loadRelativeToScript|thisFilename|hasChild|objectGlobal|sizeOf|runOffThread|setInterruptCallback|terminate|gcSchedule|schedulegc|deterministicgc|selectforgc|markColor|\\$262\\.(agent|createRealm)|\\\\[pP]\\{");

// The test can't be converted.
class Bad extends Error {}

function parseUnit(src) {
  const lines = [0];
  for (let i = 0; i < src.length; i++) {
    const c = src.charCodeAt(i);
    if (c === 10 || c === 0x2028 || c === 0x2029 || (c === 13 && src.charCodeAt(i + 1) !== 10)) lines.push(i + 1);
  }
  const at = p => lines[p.line - 1] + p.column - 1;
  let ast;
  try { ast = Reflect.parse(src, { loc: true }); } catch (e) { throw new Bad("parse"); }
  return { ast, at };
}

function patternNames(p, out) {
  if (!p) return;
  switch (p.type) {
    case "Identifier": out.add(p.name); break;
    case "ObjectPattern": for (const q of p.properties) patternNames(q.type === "Property" ? q.value : q.expression ?? q.argument, out); break;
    case "ArrayPattern": for (const q of p.elements) patternNames(q, out); break;
    case "AssignmentExpression": patternNames(p.left, out); break;
    case "SpreadExpression": patternNames(p.expression, out); break;
  }
}

function children(n) {
  const r = [];
  for (const k in n) {
    if (k === "loc" || k === "type") continue;
    const v = n[k];
    if (Array.isArray(v)) { for (const x of v) if (x && typeof x === "object" && x.type) r.push([k, x]); }
    else if (v && typeof v === "object" && v.type) r.push([k, v]);
  }
  return r;
}
const isFn = n => /Function|StaticClassBlock/.test(n.type);

function topNames(ast) {
  const names = new Set();
  for (const s of ast.body) {
    if (s.type === "FunctionDeclaration") names.add(s.id.name);
    else if (s.type === "ClassStatement") names.add(s.id.name);
    else if (s.type === "VariableDeclaration") for (const d of s.declarations) patternNames(d.id, names);
  }
  (function vars(n) {
    for (const [, c] of children(n)) {
      if (isFn(c)) continue;
      if (c.type === "VariableDeclaration" && c.kind === "var") for (const d of c.declarations) patternNames(d.id, names);
      if (c.type === "FunctionDeclaration") names.add(c.id.name);
      vars(c);
    }
  })(ast);
  return names;
}
function assignedFree(ast) {
  const r = new Set();
  (function w(n) {
    for (const [, c] of children(n)) {
      if (c.type === "AssignmentExpression") patternNames(c.left, r);
      if (c.type === "UpdateExpression" && c.argument.type === "Identifier") r.add(c.argument.name);
      if ((c.type === "ForInStatement" || c.type === "ForOfStatement") && c.left.type !== "VariableDeclaration") patternNames(c.left, r);
      w(c);
    }
  })(ast);
  for (const n of r) if (n in globalThis || n === "arguments" || n === "undefined" || n === "eval") r.delete(n);
  return r;
}

function rename(src, names) {
  const { ast, at } = parseUnit(src);
  const edits = new Map();
  const put = (pos, name, text) => {
    if (src.substr(pos, name.length) !== name) throw new Bad("position of " + name);
    edits.set(pos, [name.length, text]);
  };
  (function w(n, parent) {
    if (n.type === "Identifier") {
      if (!names.has(n.name)) return;
      if (n.loc) put(at(n.loc.start), n.name, n.name + "__K__");
      return;
    }
    if (n.type === "Property" && n.shorthand) {
      const id = n.value.type === "Identifier" ? n.value : n.value.left;
      if (n.value.type !== "Identifier") w(n.value.right, n);
      if (names.has(id.name)) put(at(id.loc.start), id.name, id.name + ": " + id.name + "__K__");
      return;
    }
    if (/^(FunctionDeclaration|FunctionExpression)$/.test(n.type) && n.id && n.loc && names.has(n.id.name)) {
      const p = at(n.loc.start);
      const isMethod = parent && (parent.type === "ClassMethod" || (parent.type === "Property" && parent.key.loc && at(parent.key.loc.start) === p) ||
        (parent.type === "Property" && parent.kind !== "init"));
      if (!isMethod && src.substr(p, n.id.name.length) === n.id.name) put(p, n.id.name, n.id.name + "__K__");
      else if (!isMethod && n.type === "FunctionDeclaration") throw new Bad("function name");
    }
    for (const [k, c] of children(n)) {
      if (k === "key" && n.type === "Property" && c.type === "Identifier") continue;
      if (k === "name" && /^Class(Method|Field)$/.test(n.type) && c.type === "Identifier") continue;
      if (k === "id" && isFn(n)) continue;
      if (k === "label") continue;
      w(c, n);
    }
  })(ast, null);
  let out = "", last = 0;
  for (const [p, [len, text]] of [...edits].sort((a, b) => a[0] - b[0])) { out += src.slice(last, p) + text; last = p + len; }
  return out + src.slice(last);
}

// The position of the next character that isn't white space or part of a comment.
function skipSpace(s, i) {
  for (;;) {
    while (i < s.length && /\s/.test(s[i])) i++;
    if (s.startsWith("//", i)) { i = s.indexOf("\n", i); if (i < 0) return s.length; }
    else if (s.startsWith("/*", i)) { i = s.indexOf("*/", i) + 2; if (i < 2) return s.length; }
    else return i;
  }
}

const parses = s => { try { Reflect.parse(s); return true; } catch (e) { return false; } };

// Split into top-level statements. Node locations leave out parentheses, so a piece that doesn't parse is joined with the next one.
function statements(src) {
  const { ast, at } = parseUnit(src);
  const r = [];
  let from = 0;
  for (let i = 0; i < ast.body.length; i++) {
    const s = ast.body[i], last = i + 1 === ast.body.length;
    let e = last ? src.length : at(s.loc.end);
    let text = src.slice(from, e);
    for (let n = 0; n < 6 && !last && !parses(text); n++) {
      const p = skipSpace(src, e);
      if (!/[);]/.test(src[p] ?? "")) break;
      e = p + 1;
      text = src.slice(from, e);
    }
    if (!last && !/Function|ClassStatement/.test(s.type) && !/;\s*$/.test(text)) {
      const m = /^[ \t]*;/.exec(src.slice(e));
      if (m) { e += m[0].length; text = src.slice(from, e); }
    }
    if (!parses(text)) { if (i + 1 === ast.body.length) throw new Bad("split"); continue; }
    if (Reflect.parse(text).body.length !== 1) {
      if (Reflect.parse(text).body.some(x => /Declaration|ClassStatement/.test(x.type) && x.kind !== undefined)) throw new Bad("split2");
    }
    r.push({ text, node: Reflect.parse(text).body.at(-1) ?? s });
    from = e;
  }
  return r;
}

function strip(src) { return src.replace(/^﻿/, "").replace(/^#!.*/, ""); }

// `let {a} = x, b;` as an assignment expression.
function asAssignment(text) {
  const i = skipSpace(text, 0), t = (text.slice(0, i) + text.slice(i).replace(/^(let|const|var)\b/, "(")).replace(/;?\s*(\/\/[^\n]*)?\s*$/, "\n);");
  return parses(t) ? t : null;
}

const guard = t => `try { ${t}\n} catch (e__) { __err(e__); }`;

function build(src, path) {
  const { ast } = parseUnit(src);
  const strict = ast.body.length && ast.body[0].type === "ExpressionStatement" && /^["']use strict["']/.test(src.slice(skipSpace(src, 0)));
  const names = topNames(ast);
  const free = assignedFree(ast);
  let mode = pick(["body", "again", "again", "split", "split"]);
  if (strict) mode = "body";
  const repeats = pick([1, 2, 2, 5, 20]);
  let top = "", main;
  if (mode === "body") {
    const implicit = new Set([...free].filter(n => !names.has(n)));
    const s = implicit.size ? rename(src, implicit) : src;
    const vals = [...names].map(n => `try { __val(${n}); } catch (e__) { __err(e__); }`).join("\n");
    main = `function B__K__() {${strict ? " 'use strict';" : ""}\n${s}\n${vals}\n}\nfunction M__K__() { try { B__K__(); } catch (e__) { __err(e__); } }`;
    if (chance(.5)) top = "M__K__(); __drain();";
  } else {
    const all = new Set([...names, ...free]);
    const st = statements(all.size ? rename(src, all) : src);
    ({ top, main } = assemble(st, [...all].map(n => n + "__K__"), mode));
  }
  const values = mode === "body" ? "" : "V__K__(); ";
  const run = `function R__K__() { __begin(__K__); for (var i = 0; i < ${repeats}; i++) { M__K__(); __drain(); } ${values}__show(__K__); }`;
  return `//R ${repeats} ${mode} ${path}\n${top}\n${main}\n${run}\n__save(__K__);\n`;
}

// Unit code from top-level statements: those that run before the snapshot and those that run after it.
function assemble(st, all, mode) {
  let top = "";
  const h = mode === "again" ? st.length : rnd(st.length + 1);
  const natural = chance(.5), later = new Set();
  const pre = [], post = [];
  st.forEach((s, i) => {
    const t = s.node.type;
    if (t === "FunctionDeclaration") { top += s.text + "\n"; return; }
    if (t === "VariableDeclaration" || t === "ClassStatement") {
      const ns = new Set();
      if (t === "ClassStatement") ns.add(s.node.id.name); else for (const d of s.node.declarations) patternNames(d.id, ns);
      const asn = t === "ClassStatement" ? `${s.node.id.name} = (${s.text}\n);` : asAssignment(s.text);
      if (asn === null) throw new Bad("declaration");
      const keep = natural && i < h;
      if (keep) pre.push(s.text); else { for (const n of ns) later.add(n); if (i < h) pre.push(guard(asn)); }
      if (i >= h || (mode === "again" && !(keep && (s.node.kind === "const")))) post.push(guard(asn));
      return;
    }
    if (i < h) pre.push(guard(s.text));
    if (i >= h || mode === "again") post.push(guard(s.text));
  });
  if (later.size) top += "let " + [...later].join(", ") + ";\n";
  top += pre.join("\n") + "\n__drain();\n";
  const main = `function M__K__() {\n${post.join("\n")}\n}\nfunction V__K__() {\n${all.map(n => `try { __val(${n}); } catch (e__) { __err(e__); }`).join("\n")}\n}`;
  return { top, main };
}

function prepare(path) {
  let src = strip(os.file.readFile(path));
  if (src.length > 60000) throw new Bad("size");
  const head = src.slice(0, 3000);
  if (path.includes("/jit-test/")) {
    const m = head.match(/^\s*\/\/\s*\|jit-test\|(.*)/m);
    if (m && /module|error|include|slow|\bskip\b|exitstatus|--/.test(m[1])) throw new Bad("header");
    // corpus.py adds the libraries.
    src = src.replace(/^\s*load\(libdir\s*\+\s*["'][^"']*["']\);?/gm, "");
    if (/\bload\(/.test(src)) throw new Bad("load");
  } else {
    const m = head.match(/^\/\/\s*\|reftest\|(.*)/m);
    // A test with `skip-if` can be tried: it is left out later if it fails in the native shell.
    if (m && /module|error|slow|\bskip\b(?!-if)/.test(m[1])) throw new Bad("header");
    if (/^flags:.*(module|raw)/m.test(src) || /^negative:/m.test(src)) throw new Bad("header");
  }
  const code = src.replace(/\/\*---[^]*?---\*\//, "");
  const bad = code.match(BAD);
  if (bad) throw new Bad("uses " + bad[0]);
  return code;
}

function encodeUtf8(s) {
  const e = unescape(encodeURIComponent(s.toWellFormed ? s.toWellFormed() : s));
  const a = new Uint8Array(e.length);
  for (let i = 0; i < e.length; i++) a[i] = e.charCodeAt(i);
  return a;
}

for (const line of os.file.readFile(listFile).split("\n")) {
  if (!line) continue;
  const [id, path] = line.split("\t");
  srand(seed + ":" + id);
  try {
    os.file.writeTypedArrayToFile(`${outdir}/${id}.unit`, encodeUtf8(build(prepare(path), path)));
  } catch (e) {
    print(`${id}\t${e instanceof Bad ? e.message : "INTERNAL " + e + " " + e.stack.split("\n")[0]}`);
  }
}

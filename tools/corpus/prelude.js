// Logs the results of converted tests as text and prints them per unit, for corpus.py. `@> <n>` comes before unit n runs. After it, `@@ <n>`,
// the log and `## <entries> <hash>` are printed.
var __log = [], __chars = 0, __hash = 0, __count = 0;
function __out(s) {
  // A function with a handler isn't inlined.
  try { __count++; } catch (e) {}
  for (var i = 0; i < s.length; i++) __hash = (Math.imul(__hash, 31) + s.charCodeAt(i)) | 0;
  if (__chars < 3000) { __chars += s.length; __log.push(s); }
}
function __str(s) {
  var h = 0, t = "";
  for (var i = 0; i < s.length; i++) {
    var c = s.charCodeAt(i);
    h = (h * 31 + c) | 0;
    if (i < 60) t += c >= 32 && c < 127 ? s[i] : "\\u" + c.toString(16);
  }
  return '"' + t + '"' + (s.length > 60 ? "#" + s.length + ":" + h : "");
}
function __fold(v, d) {
  switch (typeof v) {
    case "number": return v === 0 && 1 / v < 0 ? "-0" : String(v);
    case "string": return __str(v);
    case "bigint": return String(v) + "n";
    case "symbol": return "symbol";
    case "function": return "function";
    case "object": break;
    default: return String(v);
  }
  if (v === null) return "null";
  if (d <= 0) return "object";
  try {
    if (Array.isArray(v)) {
      var s = "[" + v.length + ":";
      for (var i = 0; i < v.length && i < 12; i++) s += (i in v ? __fold(v[i], d - 1) : "hole") + ",";
      return s + "]";
    }
    if (v instanceof Error) return "error " + v.name;
    var keys = Object.keys(v);
    // The global objects of the shells differ.
    if (keys.length > 200) return "large object";
    var r = "{" + keys.length + ":";
    for (var j = 0; j < keys.length && j < 12; j++) {
      if (keys[j] !== "message" && keys[j] !== "stack") r += keys[j] + "=" + __fold(v[keys[j]], d - 1) + ",";
    }
    return r + "}";
  } catch (e) {
    return "throws";
  }
}
function __val(v) { __out("v " + __fold(v, 3)); }
function __err(e) {
  var n;
  try { n = typeof e === "object" && e !== null ? "error " + e.name : __fold(e, 1); } catch (x) { n = "throws"; }
  __out("! " + n);
}
function __show(n) {
  print0("@@ " + n);
  for (var i = 0; i < __log.length; i++) print0(__log[i]);
  print0("## " + __count + " " + __hash);
  __log = []; __chars = 0; __hash = 0; __count = 0;
}
var __saved = [];
function __save(n) { __saved[n] = [__log, __chars, __hash, __count]; __log = []; __chars = 0; __hash = 0; __count = 0; }
function __begin(n) { print0("@> " + n); var s = __saved[n]; __log = s[0]; __chars = s[1]; __hash = s[2]; __count = s[3]; }
function __drain() { try { drainJobQueue(); } catch (e) { __err(e); } }
var print0 = print, assertEq0 = assertEq;
var print = function (...a) { for (var i = 0; i < a.length; i++) __out("p " + __fold(a[i], 1)); };
var putstr = print, printErr = print;
var assertEq = function (a, b) { try { __out("= " + __fold(a, 1)); } catch (e) {} if (!Object.is(a, b)) throw new Error("assertEq"); };
var setJitCompilerOption = function () {};
var libdir = "";
var help = function () {};
// Tests that change the builtins disturb the other tests of a batch. This fingerprint shows whether a test did that.
function __builtins() {
  var r = "";
  for (var n of ["Object", "Function", "Array", "String", "Number", "Boolean", "Symbol", "RegExp", "Map", "Set", "Promise", "Math", "JSON", "Reflect", "Error", "BigInt", "Proxy"]) {
    for (var o of [globalThis[n], globalThis[n] && globalThis[n].prototype]) {
      if (!o) { r += "-"; continue; }
      for (var k of Reflect.ownKeys(o)) {
        var d = Reflect.getOwnPropertyDescriptor(o, k);
        r += String(k) + (d.writable ? 1 : 0) + (d.configurable ? 1 : 0) + typeof d.value + typeof d.get;
        if (typeof d.value === "function") r += __ids.get(d.value) ?? "new";
      }
      r += Object.isExtensible(o);
    }
  }
  return r;
}
var __ids = new Map();
(function () {
  for (var n of Object.getOwnPropertyNames(globalThis)) {
    var c = globalThis[n];
    for (var o of [c, c && c.prototype]) {
      if (o === null || (typeof o !== "object" && typeof o !== "function")) continue;
      for (var k of Reflect.ownKeys(o)) {
        var d = Reflect.getOwnPropertyDescriptor(o, k);
        if (typeof d.value === "function" && !__ids.has(d.value)) __ids.set(d.value, __ids.size);
      }
    }
  }
})();
// Called after the libraries of the tests, to log what the tests check. The compiler doesn't inline functions with a handler, so the code of
// a test isn't dominated by these functions.
function __hookHarness() {
  reportCompare = function (a, b) { try { __out("r " + __fold(a, 1) + " " + __fold(b, 1)); } catch (e) {} };
  if (typeof assert !== "function") return;
  assert.sameValue = function (a, b, m) {
    try { __out("= " + __fold(a, 1)); } catch (e) { __out("fold"); }
    if (!Object.is(a, b)) throw new Test262Error(m);
  };
  assert.notSameValue = function (a, b, m) {
    try { __out("n " + __fold(a, 1)); } catch (e) { __out("fold"); }
    if (Object.is(a, b)) throw new Test262Error(m);
  };
  $DONE = function (e) { try { __out("done"); } catch (x) {} if (e) __err(e); };
}

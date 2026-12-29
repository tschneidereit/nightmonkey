// Compiled code uses the values of global constants directly. It is compiled before the script's
// top level runs, so all declarations and changes come afterwards.

function read() { return typeof K === "undefined" ? "none" : K; }
assertEq(read(), "none");
var K = 5;
assertEq(read(), 5);
K = 6;
assertEq(read(), 6);

// A setter that ignores the constant.
Object.defineProperty(globalThis, "accessor", { get: () => 8, set() {} });
function readAccessor() { return accessor; }
accessor = 7;
assertEq(readAccessor(), 8);

function readImplicit() { return typeof implicit === "undefined" ? "none" : implicit; }
implicit = 3;
assertEq(readImplicit(), 3);
delete globalThis.implicit;
assertEq(readImplicit(), "none");
implicit = 3;
Object.defineProperty(globalThis, "implicit", { value: 4 });
assertEq(readImplicit(), 4);

// Defining and deleting by a computed key converts the key once.
let conversions = 0;
const key = { toString() { conversions++; return "computed"; } };
Object.defineProperty(globalThis, key, { value: 1, configurable: true });
assertEq(conversions, 1);
delete globalThis[key];
assertEq(conversions, 2);
assertEq("computed" in globalThis, false);

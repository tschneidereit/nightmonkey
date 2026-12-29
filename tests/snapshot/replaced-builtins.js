// The program's top level runs before the compiled code is activated. Builtins
// that it replaces must not be taken for the originals.

Math.floor = Math.ceil;
Math.abs = x => "abs" + x;
String.prototype.charCodeAt = () => 42;
String.prototype.indexOf = String.prototype.lastIndexOf;
Array.prototype.push = function (x) { this[this.length] = "push" + x; return -1; };
RegExp.prototype.test = () => "test";
Map.prototype.get = () => "get";
Object.prototype.hasOwnProperty = () => "own";

function check(actual, expected) {
  if (actual !== expected) {
    throw new Error("got " + String(actual) + ", expected " + String(expected));
  }
}

function push(x) { var a = []; return a.push(x) + a[0]; }

function main() {
  var map = new Map([[1, 2]]);
  for (var i = 0; i < 20; i++) {
    check(Math.floor(1.5), 2);
    check(Math.ceil(1.5), 2);
    check(Math.abs(-2), "abs-2");
    check("a".charCodeAt(0), 42);
    check("aba".indexOf("a"), 2);
    check(push(5), "-1push5");
    check(/a/.test("b"), "test");
    check(map.get(1), "get");
    check({}.hasOwnProperty("x"), "own");
  }
}

// Uint32Array elements past int32, and doubles and values of unknown type that are
// stored in integer elements. A Uint8ClampedArray takes the generic path for these.

function read(a, i) { return a[i]; }
function storeUint32(a, i, x) { x = x * 1; a[i] = x; }
function storeClamped(a, i, x) { x = x * 1; a[i] = x; }
function storeUnknown(a, i, o) { a[i] = o.v; }

var uint32 = new Uint32Array(3), clamped = new Uint8ClampedArray(3);
for (var i = 0; i < 40; i++) {
  for (var [x, stored] of [[-1.5, 2 ** 32 - 1], [2 ** 32 + 5.5, 5], [-(2 ** 70), 0], [NaN, 0]]) {
    storeUint32(uint32, 1, x);
    assertEq(read(uint32, 1), stored);
    storeUnknown(uint32, 2, { v: x });
    assertEq(read(uint32, 2), stored);
  }
  storeClamped(clamped, 1, 2.5);
  storeClamped(clamped, 2, 300);
  assertEq(clamped.join(), "0,2,255");
}

// Values that aren't numbers, and missing elements.
storeUnknown(uint32, 0, { v: "58.5" });
assertEq(read(uint32, 0), 58);
var error = null;
try { storeUnknown(uint32, 0, { v: 1n }); } catch (e) { error = e; }
assertEq(error instanceof TypeError, true);
storeUint32(uint32, 9, 2);
assertEq(read(uint32, 9), undefined);
detachArrayBuffer(uint32.buffer);
storeUint32(uint32, 1, 1);
assertEq(read(uint32, 1), undefined);

// A Uint32Array under masks and shifts.
function copy(src, out) {
  for (var i = 0; i < src.length; i++) {
    var p = src[i];
    out[i] = (p & 0xffff) + (((p >> 16) & 0xffff) << 16);
  }
}
var src = new Uint32Array([1, 0x80000000, 0xdeadbeef]), out = new Uint32Array(3);
for (var i = 0; i < 20; i++) copy(src, out);
assertEq(out.join(), src.join());

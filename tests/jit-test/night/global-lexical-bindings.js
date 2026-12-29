// Compiled code reads and writes top-level `let` bindings in their slots in the global lexical
// environment. Check bindings that aren't initialized, writes by other code, slots that move, and
// properties of the global object with the same name.

function repeat(f, want) {
  for (let i = 0; i < 40; i++) {
    let got;
    try {
      got = f(i);
    } catch (e) {
      got = e.constructor.name;
    }
    assertEq(got, want);
  }
}

const read = () => binding;
repeat(read, "ReferenceError");
let binding = 5;
repeat(read, 5);

function writeAndRead(v) {
  binding = v;
  evaluate("binding = binding + 1");
  return binding - v;
}
repeat(writeAndRead, 1);
// More bindings move the environment's slots.
evaluate(Array.from({ length: 200 }, (_, i) => `let many${i} = ${i};`).join(""));
repeat(writeAndRead, 1);

globalThis.shadowed = 1;
const readShadowed = () => shadowed;
const writeShadowed = v => { shadowed = v; };
repeat(readShadowed, 1);
writeShadowed(1);
evaluate("let shadowed = 'lexical';");
repeat(readShadowed, "lexical");
writeShadowed(2);
globalThis.shadowed = 3;
repeat(readShadowed, 2);
assertEq(globalThis.shadowed, 3);

// This binding stays uninitialized, because its script throws.
globalThis.dead = 1;
const readDead = () => dead;
repeat(readDead, 1);
try {
  evaluate("throw 1; let dead = 5;");
} catch (e) {}
repeat(readDead, "ReferenceError");

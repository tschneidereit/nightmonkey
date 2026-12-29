// The names of private fields stand for the symbols of one evaluation of the class. Check a class
// that the snapshot holds once, and one that it holds twice.

function same(got, want) {
  if (got !== want) throw new Error(`got ${String(got)}, want ${String(want)}`);
}
function isTypeError(f) {
  try { f(); } catch (e) { return e instanceof TypeError; }
  return false;
}

class Once {
  #n = 10;
  next() { return ++this.#n; }
  static peek(o) { return o.#n; }
}
const evaluate = start => class {
  #n = start;
  next() { return ++this.#n; }
  static peek(o) { return o.#n; }
};
const Twice = [evaluate(20), evaluate(30)];
const once = new Once(), twice = Twice.map(C => new C());

function main() {
  for (let i = 1; i <= 40; i++) {
    same(once.next(), 10 + i);
    same(new Once().next(), 11);
    twice.forEach((o, k) => same(o.next(), 10 * k + 20 + i));
    same(isTypeError(() => Once.peek(twice[0])), true);
    same(isTypeError(() => Twice[0].peek(twice[1])), true);
  }
}

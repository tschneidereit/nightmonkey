// The methods of a class are compiled for its layout and those of its subclasses. Check subclasses
// that move a field of the parent class, and constructors that add fields through a method or a
// builtin.

function same(got, want) {
  if (!Object.is(got, want)) throw new Error(`got ${String(got)}, want ${String(want)}`);
}

class Shape {
  constructor(x) { this.x = x; this.n = 0; }
  sum() { this.n++; return this.x + this.n; }
}
class Box extends Shape {
  constructor(x) { super(x); this.h = 2; }
  sum() { return super.sum() + this.h; }
}
class Moved extends Shape {
  constructor(x) { super(x); delete this.x; this.x = x; }
}

// The parent's constructor adds its fields only through a method, which a subclass overrides.
class Cards {
  constructor() { this.clear(); }
  clear() { this.cards = []; this.rank = 0; }
  take(c) { this.cards.push(c); this.rank += c; return this.rank; }
}
class Player extends Cards {
  constructor() { super(); this.wins = 1; }
  score() { return this.rank + this.wins; }
}
class Dealer extends Player {
  clear() { this.deck = 52; super.clear(); }
}

// The layout of a class ends where a builtin adds a property.
class Ident {
  constructor() {
    Object.defineProperty(this, "id", { value: 7 });
    this.n = 1;
  }
  count() { this.n++; return this.id + this.n; }
}

function main() {
  for (let i = 0; i < 40; i++) {
    same(new Shape(i).sum(), i + 1);
    same(new Box(i).sum(), i + 3);
    same(new Moved(i).sum(), i + 1);
    for (const cards of [new Player(), new Dealer()]) {
      same(cards.take(i), i);
      same(cards.score(), i + 1);
    }
    same(new Ident().count(), 9);
  }
}

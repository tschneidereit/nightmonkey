// A constructor stores its object in one of the object's own fields. The assignment's
// result is the object after the field was added, so the uses of the result must not have
// the object's state from before.

function List(tag) {
  this.next = this.prev = this;
  this.tag = tag;
}
function Alias(n) {
  const self = (this.self = this);
  self.a = n;
  self.self = n + 1;
  self.b = n + 2;
}
function Key(n) {
  this.count = n;
  this[(this.owner = this).count] = n;
}

for (let i = 0; i < 30; i++) {
  const l = new List(i);
  assertEq(l.next === l && l.prev === l, true);
  assertEq(l.tag, i);
  assertEq(Object.keys(l).join(), "prev,next,tag");
  assertEq(JSON.stringify(new Alias(i)), JSON.stringify({ self: i + 1, a: i, b: i + 2 }));
  const k = new Key(i);
  assertEq(k.owner, k);
  assertEq(k[i], i);
  assertEq(Object.keys(k).join(), `${i},count,owner`);
}

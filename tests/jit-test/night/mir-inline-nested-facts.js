// Facts about the caller's objects outlive calls inlined two levels deep, unless the inlined code
// changes an object's layout or its fields' types.

function List(items) { this.items = items; }
List.prototype.size = function () { return this.items.length; };
List.prototype.at = function (i) { return this.items[i]; };

function Plan(list) { this.list = list; this.total = 0; this.limit = 1e9; }
Plan.prototype.size = function () { return this.list.size(); };
Plan.prototype.at = function (i) { return this.list.at(i); };
Plan.prototype.add = function (x) {
  if (x > this.limit) {
    throw new RangeError("limit " + this.limit);
  }
  this.total = this.total + x;
};
Plan.prototype.run = function () {
  for (let i = 0; i < this.size(); i++) {
    const item = this.at(i);
    this.add(item.get(this));
  }
  return this.total;
};

function Item(v) { this.v = v; }
Item.prototype.get = function (plan) { return this.v; };
function Hook(f) { this.f = f; }
Hook.prototype.get = function (plan) { this.f(plan); return 0; };

// A plan with the items 0 to 9, of which the one at 4 calls `hook`.
function plan(hook) {
  const items = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map(v => new Item(v));
  if (hook) {
    items[4] = new Hook(hook);
  }
  return new Plan(new List(items));
}

function run() {
  const cases = [
    [null, 45],
    [p => { p.list = new List([0, 1, 2, 3, 4, 100].map(v => new Item(v))); }, 106],
    [p => { delete p.limit; p.limit = 1e9; }, 41],
    [p => { p.total = p.total + 0.5; }, 41.5],
    [p => { p.size = () => 7; }, 17],
  ];
  for (const [hook, want] of cases) {
    for (let j = 0; j < 20; j++) {
      assertEq(plan(hook).run(), want);
    }
  }

  const p = plan(null);
  p.limit = 6;
  let message;
  try {
    p.run();
  } catch (e) {
    message = e.message;
  }
  assertEq(message, "limit 6");
  assertEq(p.total, 21);
}
run();

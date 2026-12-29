// Stores in loops are compiled inline. The class predicts int32 or a string for the field.
// The analysis doesn't see that values of other types are stored too.
class Cell {
  constructor(value) { this.value = value; }
  type() { return typeof this.value; }
  isSet() { return this.value ? true : false; }
}
const cells = [];
for (let i = 0; i < 20; i++) cells.push(new Cell(i));

function setAll(list, value) {
  for (let i = 0; i < list.length; i++) list[i].value = value;
}
function setNew(value) {
  const list = [];
  for (let i = 0; i < 20; i++) {
    const cell = new Cell("new");
    list.push(cell);
    cell.value = value;
  }
  return list;
}

function check(list, value) {
  for (const cell of list) {
    if (cell.type() !== typeof value || cell.isSet() !== Boolean(value) || cell.value !== value) {
      throw new Error(`got ${cell.type()} ${String(cell.value)}, want ${String(value)}`);
    }
  }
}

const stored = [0, "s", 0, "s", 0, "s"];
function storeAll() {
  for (const value of stored) {
    setAll(cells, value);
    check(cells, value);
    check(setNew(value), value);
  }
}

function main() {
  for (let round = 0; round < 10; round++) storeAll();
  [null, 0.1, {}, undefined, true, 5n].forEach((value, i) => Reflect.set(stored, i, value));
  for (let round = 0; round < 10; round++) storeAll();
}

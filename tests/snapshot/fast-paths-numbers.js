// Bit operations on fields of unknown type and accesses to typed arrays have a
// fast path in the MIR.
// mir: guard\.unbox\.to_int32 v\d+ -> ok b(\d+)\((v\d+): i32\)(?:(?!func).)*?\nb\1\(\2: i32\):\n(?:  v\d+ = const[^\n]*\n)*  v\d+ = i32\.or \2
// mir: load_ta v\d+, v\d+ -> ok b\d+\(v\d+: int\[0,4294967295\]\)
// mir: load_ta v\d+, v\d+ -> ok b(\d+)\((v\d+): f64\)(?:(?!func).)*?guard\.unbox\.f64num v\d+ -> ok b\1\(\2: f64\)
// mir: guard\.unbox\.to_int32 v\d+ -> ok b(\d+)\((v\d+): i32\)(?:(?!func).)*?\nb\1\(\2: i32\):\n  store_ta v\d+, v\d+, \2
function Box(x) { this.x = x; }
function or(box) { var x = box.x; return x | 8; }
function next(words, i) { return words[i] + 1; }
function twice(numbers, i) { return numbers[i] * 2; }
function store(words, i, box) { words[i] = box.x; }

var boxes = [1, -1.5, "3", null, 2 ** 32 + 5].map(x => new Box(x));
var words = new Uint32Array(5), numbers = new Float64Array(5);

function main() {
  var result = "";
  for (var i = 0; i < 5; i++) {
    numbers[i] = i / 4;
    store(words, i, boxes[i]);
    result += or(boxes[i]) + " " + next(words, i) + " " + twice(numbers, i) + ",";
  }
  if (result !== "9 2 0,-1 4294967296 0.5,11 4 1,8 1 1.5,13 6 2,") throw new Error(result);
}

// `a[i >>> 2] |= x` takes its index as an int32, and goes on in the MIR if the
// element is missing.
// mir: (v\d+)[^\n]* = i32\.ushr [^\n]*\n  (v\d+)[^\n]* = to_int32 \1\n(?:(?!func).)*?load_elem v\d+, \2 -> ok b(\d+)\((v\d+): val\), fail b(\d+)\n(?:(?!func).)*?\nb\5:\n(?:(?!\nb\d).)*?getelem\.data v\d+, v\d+ -> ok b\3\(\4: val\)
function pack(bytes) {
  var words = [];
  for (var i = 0; i < bytes.length; i++) words[i >>> 2] |= bytes[i] << (i & 3) * 8;
  return words;
}

var bytes = [1, 2, 3, 4, 5, 6, 7, 8, 9];

function main() {
  var words = pack(bytes).join();
  if (words !== "67305985,134678021,9") throw new Error(words);
}

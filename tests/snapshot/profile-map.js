// The body of a loop over a Map never ran for the profile.
// profile
// options: --cold-blocks exit
function list(map) {
  let s = "";
  map.forEach((v, k) => { s += `${k}=${v},`; });
  for (const [k, v] of map) s += `${k}=${v};`;
  return s;
}
function main() {
  const profiling = os.getenv("NIGHT_PROFILE") !== undefined;
  const s = list(new Map(profiling ? [] : [[1, 2], [3, 4]]));
  if (s !== (profiling ? "" : "1=2,3=4,1=2;3=4;")) throw new Error(s);
}

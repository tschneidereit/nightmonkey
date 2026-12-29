// A call whose result isn't used may run a variant of the builtin that doesn't
// create the result. Everything else about the call must stay the same.

function splices() {
  let a = [1, 2, 3, 4];
  a.splice(1, 2);
  assertEq(a.join(), "1,4");
  assertEq(a.splice(0, 1).join(), "1");
  assertEq(a.join(), "4");
  let speciesReads = 0;
  class Sub extends Array {
    static get [Symbol.species]() { speciesReads++; return Array; }
  }
  let s = Sub.of(1, 2, 3);
  s.splice(0, 1);
  assertEq(s.join(), "2,3");
  assertEq(speciesReads, 1);
}

let log;
function thens() {
  let p = Promise.resolve(1);
  p.then(v => { log.push(v); });
  p.then(v => { log.push(v + 1); }).then(() => { log.push("chained"); });
  Promise.reject(2).catch(v => { log.push("caught" + v); });
  let constructed = 0;
  class Sub extends Promise {
    constructor(f) { super(f); constructed++; }
  }
  let sub = Sub.resolve(3);
  sub.then(v => { log.push("sub" + v); });
  assertEq(constructed, 2);
}

for (let i = 0; i < 40; i++) {
  splices();
  log = [];
  thens();
  drainJobQueue();
  assertEq(log.join(), "1,2,caught2,sub3,chained");
}

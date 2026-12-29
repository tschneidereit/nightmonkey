// An `await` of a settled value doesn't suspend if no other job is queued. This
// must not change the order of any observable step. The jobs run after the
// script, because that needs a stack without other frames.

let log;

async function callee() {
  await 1;
  log.push("resumed");
}

async function steps() {
  await null;
  log.push(await Promise.resolve(5), await 1, typeof await {});

  // Another job is queued.
  Promise.resolve().then(() => log.push("job"));
  await 2;
  log.push("after job");

  // The caller goes on before an await in the callee does.
  let c = callee();
  log.push("caller");
  await c;

  try { await Promise.reject("rejected"); } catch (e) { log.push(e); }
  let { promise, resolve } = Promise.withResolvers();
  Promise.resolve().then(() => resolve("later"));
  log.push(await promise);

  // Values whose `then` or `constructor` is observable.
  log.push(await { then(f) { f("thenable"); } });
  await { get then() { log.push("get then"); } };
  let own = Promise.resolve("own");
  Object.defineProperty(own, "constructor", {
    get() { log.push("get constructor"); return Promise; },
  });
  log.push(await own);

  async function* values() {
    yield await 1;
    yield Promise.resolve(2);
  }
  for await (let v of values()) log.push("value" + v);
}

const expected = "5,1,object,job,after job,caller,resumed,rejected,later,thenable,get then," +
                 "get constructor,own,value1,value2";

async function repeat() {
  for (let i = 0; i < 10; i++) {
    log = [];
    await steps();
    assertEq(log.join(), expected);
  }
  let gets = 0;
  Object.defineProperty(Promise.prototype, "constructor", { get() { gets++; return Promise; } });
  await Promise.resolve(1);
  assertEq(gets, 1);
}
repeat().catch(e => {
  // An unhandled rejection doesn't fail the test.
  print(e + "\n" + e.stack);
  quit(3);
});

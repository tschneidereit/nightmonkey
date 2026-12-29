// Endless loops of yields, awaits and iterator steps handle an interrupt soon
// after it is requested. If the callback returns false, they end without running
// any `finally` block.

let handled, unhandled, finished;

// Called by each iteration of a loop. Returns whether to leave the loop.
function step() {
  if (handled == 3 || ++unhandled > 3) return true;
  interruptIf(true);
  return false;
}

function* numbers() {
  for (let i = 0; ; i++) yield i;
}

let loops = {
  generator() {
    for (let v of numbers()) if (step()) break;
  },
  unstartedGenerators() {
    while (!step()) {
      let [] = numbers();
    }
  },
  growingArray() {
    let a = [0];
    for (let v of a) {
      a.push(v);
      if (step()) break;
    }
  },
  growingMap() {
    let m = new Map([[0, 0]]);
    for (let [k] of m) {
      m.set(k + 1, 0);
      if (step()) break;
    }
  },
  arrayNext() {
    let it = [].values();
    while (!step()) it.next();
  },
  async awaitedValues() {
    // Everything after this runs in a job.
    await 0;
    while (!step()) await 1;
  },
  async asyncGenerator() {
    for await (let v of (async function* () { yield* numbers(); })()) if (step()) break;
  },
};

function start(name) {
  try {
    loops[name]();
    drainJobQueue();
  } finally {
    finished = true;
  }
}

function run(name, answer) {
  handled = unhandled = 0;
  finished = false;
  setInterruptCallback(() => {
    handled++;
    unhandled = 0;
    gc();
    return answer;
  });
  return evaluate(`start("${name}")`, { catchTermination: true });
}

for (let name in loops) {
  run(name, true);
  assertEq(handled, 3, name);
  assertEq(finished, true, name);

  // The job queue goes on after a job is terminated.
  let isAsync = loops[name].constructor !== Function;
  assertEq(run(name, false), isAsync ? undefined : "terminated", name);
  assertEq(handled, 1, name);
  assertEq(finished, isAsync, name);
}

// A termination sets the shell's exit status.
quit(0);

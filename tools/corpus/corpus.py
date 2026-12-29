#!/usr/bin/env python3
"""Run SpiderMonkey's tests through the snapshot flow and compare the results with a native shell.

  corpus.py prepare <workdir> --native <js> <test file or directory>...
  corpus.py run <workdir> --native <js> --build <dir> [lane]...
  corpus.py one <workdir> --native <js> --build <dir> <lane> <unit>...

`prepare` converts the tests to units (see convert.js) and records which of them work in the native shell. `run` compiles the units in
batches and compares each unit's output. `one` runs one unit, or several as one program, and keeps all files in <workdir>/one.
The README describes the results.
"""
import argparse, collections, concurrent.futures as cf, functools, os, random, re, resource, subprocess, sys, tempfile, threading

HERE = os.path.dirname(os.path.realpath(__file__))
EXCLUDES = os.path.join(HERE, "../../tests")
# Lanes and the options of `nightmonkey`. `s<n>` is `mir` with `--mir-stress <n>`.
LANES = {"mir": [], "base": ["--pipeline", "baseline"]}
LOAD = re.compile(r"""^\s*load(RelativeToScript)?\((?:libdir\s*\+\s*)?["']([^"']*)["']\);?""", re.M)
COMPILE_SECONDS, RUN_SECONDS = 240, 120


def lane_options(lane):
    return ["--mir-stress", lane[1:]] if re.fullmatch(r"s\d+", lane) else LANES[lane]


def read(path):
    with open(path, "rb") as f:
        return f.read().decode("latin1")


def lines(path):
    # Not splitlines(), which also splits at characters that a test may contain.
    return [l for l in read(path).split("\n") if l]


def write(path, text):
    with open(path, "wb") as f:
        f.write(text.encode("latin1"))


def sh(cmd, seconds, out):
    """Runs a command with its output in a file. Returns the exit code, or None if it takes too long."""
    with open(out, "wb") as f:
        try:
            return subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=seconds).returncode
        except subprocess.TimeoutExpired:
            return None


@functools.lru_cache(maxsize=None)
def libraries(path):
    """The files that a test needs: the libraries that a jit-test loads, or the shell.js files of a jstest's directories."""
    files = []
    if "/jit-test/" in path:
        libdir = path[: path.index("/jit-test/")] + "/jit-test/lib"

        def add(file):
            for relative, name in LOAD.findall(read(file)):
                lib = os.path.normpath(os.path.join(os.path.dirname(file) if relative else libdir, name))
                if os.path.exists(lib) and lib not in files:
                    add(lib)
                    files.append(lib)

        add(path)
    else:
        directory, rest = path[: path.index("/src/tests/")] + "/src/tests", path[path.index("/src/tests/") + 11 :].split("/")
        for name in rest:
            shell = f"{directory}/shell.js"
            if os.path.exists(shell) and os.path.getsize(shell):
                files.append(shell)
            directory += "/" + name
    return tuple(files)


def sections(text):
    """Returns the output of each unit by number, and the number of the unit that was running when the output ended (or None)."""
    r, running = {}, None
    for part in re.split(r"^@> ", text, flags=re.M)[1:]:
        n = int(part.split("\n", 1)[0])
        m = re.search(r"^@@ \d+\n(.*^## [-\d ]+$)", part, re.M | re.S)
        if m:
            # The sign of a NaN isn't specified, so ignore it, and then the hash as well.
            t = re.sub(r"(?i)fff8(0{4,})", r"7FF8\1", m.group(1))
            r[n], running = (re.sub(r"(?m)^## (\d+) .*", r"## \1", t) if re.search(r"(?i)7ff80{4,}", t) else t), None
        else:
            running = n
    return r, running


class Work:
    def __init__(self, a, tmp):
        self.a, self.tmp, self.dir = a, tmp, os.path.realpath(a.workdir)
        self.paths, self.state = {}, {}

    def load(self):
        for line in lines(f"{self.dir}/units.tsv"):
            u, self.state[u], self.paths[u] = line.split("\t")

    def batches(self, units, size):
        """Only units with the same libraries can be in one program."""
        by = collections.defaultdict(list)
        for u in units:
            by[libraries(self.paths[u])].append(u)
        return [us[i : i + size] for us in by.values() for i in range(0, len(us), size)]

    def program(self, units, marks=False):
        """A program that runs the units. With `marks`, it also prints the numbers of the units that change the builtins."""
        mark = lambda i: f" __mark({i});" if marks else ""
        parts = [read(f"{HERE}/prelude.js")]
        parts += [LOAD.sub("", read(f)) for f in libraries(self.paths[units[0]])]
        parts.append("__hookHarness();")
        if marks:
            parts.append('var __b = __builtins(), __bad = "";')
            parts.append('function __mark(i) { var b = __builtins(); if (b !== __b) { __bad += i + ","; __b = b; } }')
        parts += [read(f"{self.dir}/units/{u}.unit").replace("__K__", str(i)) + mark(i) for i, u in enumerate(units)]
        calls = " ".join(f"R{i}();{mark(i)}" for i in range(len(units)))
        end = 'print0("BAD " + __bad);' if marks else ""
        return "\n".join(parts) + f'\nfunction main() {{ {calls} {end} print0("END"); }}\n'

    def file(self, name, keep):
        return f"{self.dir}/one/{name}" if keep else f"{self.tmp}/{name}-{threading.get_ident()}"

    def native(self, units, marks=False, keep=False):
        """The output of the native shell, or None if a unit stops the program."""
        p = self.file("native", keep)
        write(p + ".js", self.program(units, marks) + "main();\n")
        rc = sh([self.a.native, p + ".js"], 10 if marks else 60, p + ".out")
        text = read(p + ".out")
        return text if rc == 0 and text.endswith("END\n") else None

    def snapshot(self, units, lane, compiler="winch", keep=False):
        """Compiles and runs a program. Returns the kind of the failure (None if it ran to the end) and the output."""
        p = self.file(lane, keep)
        write(p + ".js", self.program(units))
        cmd = [f"{self.a.build}/bin/nightmonkey", "--shell", f"{self.a.build}/bin/js", p + ".js", "-o", p + ".wasm"]
        wasm = p + ".wasm"
        if lane == "interp":
            wasm = p + ".snapshot.wasm"
            cmd += ["--keep-snapshot", wasm]
        else:
            cmd += ["--strict-coverage", *lane_options(lane)]
        rc = sh(cmd, COMPILE_SECONDS, p + ".log")
        if rc != 0:
            errors = [l for l in lines(p + ".log") if not l.startswith("night: ")]
            return "compile", " ".join(errors)[-400:] if rc else f"no result after {COMPILE_SECONDS} s"
        # Winch compiles with much less CPU time than Cranelift.
        cmd = ["wasmtime", "run", "-C", f"compiler={compiler}", "-W", "max-wasm-stack=134217728,max-memory-size=2147483648", wasm]
        rc = sh(cmd, RUN_SECONDS, p + ".out")
        return "timeout" if rc is None else "trap" if rc else None, read(p + ".out")

    def alone(self, u, lane):
        """Repeats a difference with a program that has only this unit, and with Cranelift."""
        want = self.native([u])
        if want is None:
            return "native", "fails alone"
        kind, text = self.snapshot([u], lane, "cranelift")
        if kind == "compile":
            return kind, text
        got, want = sections(text)[0].get(0), sections(want)[0].get(0)
        if kind is None and got == want:
            return "batch-only", ""
        ikind, itext = self.snapshot([u], "interp", "cranelift")
        if (kind, got) == (ikind, sections(itext)[0].get(0)):
            return "interpreter", ""
        if kind:
            return kind, text[-300:].replace("\n", " ")
        differences = [f"{x} <> {y}" for x, y in zip(want.split("\n"), (got or "").split("\n")) if x != y]
        return "wrong", differences[0][:300] if differences else "one of the outputs is longer"

    def compare(self, units, lane):
        """Yields (unit, kind, detail) for each unit that differs."""

        def repeat(i):
            k, detail = self.alone(units[i], lane)
            return units[i], k, f"{kind or 'wrong'} in the batch {' '.join(units)}" if k == "batch-only" else detail

        want = self.native(units)
        kind, text = self.snapshot(units, lane) if want else ("native", "fails alone")
        if kind in ("native", "compile"):
            if len(units) == 1:
                yield units[0], kind, text
                return
            h = len(units) // 2
            yield from self.compare(units[:h], lane)
            yield from self.compare(units[h:], lane)
            return
        want, (got, running) = sections(want)[0], sections(text)
        different = [i for i in got if got[i] != want.get(i)]
        interp = sections(self.snapshot(units, "interp")[1])[0] if different else {}
        for i in different:
            yield (units[i], "interpreter", "") if got[i] == interp.get(i) else repeat(i)
        if kind:
            i = running if running is not None else max(got, default=0)
            yield repeat(i)
            if units[i + 1 :]:
                yield from self.compare(units[i + 1 :], lane)


def find_tests(args):
    excluded = set()
    for f in os.listdir(EXCLUDES):
        if "-excludes" in f:
            excluded |= {l.strip() for l in lines(f"{EXCLUDES}/{f}") if l[0] != "#"}
    tests = set()
    for arg in map(os.path.realpath, args):
        if os.path.isdir(arg):
            tests |= {f"{d}/{f}" for d, _, fs in os.walk(arg) for f in fs}
        else:
            tests.add(arg)
    wanted = lambda p: p.endswith(".js") and not re.search(r"/(shell|browser)\.js$|_FIXTURE\.js$", p)
    return sorted(p for p in tests if wanted(p) and re.sub(r".*/src/(jit-test/tests|tests)/", "", p) not in excluded)


def prepare(w):
    a = w.a
    os.makedirs(f"{w.dir}/units")
    tests = find_tests(a.tests)
    random.Random(a.seed).shuffle(tests)
    w.paths = {str(i): p for i, p in enumerate(tests[: a.sample])}
    write(f"{w.tmp}/list", "".join(f"{u}\t{p}\n" for u, p in w.paths.items()))
    if sh([a.native, f"{HERE}/convert.js", f"{w.tmp}/list", f"{w.dir}/units", str(a.seed)], None, f"{w.tmp}/skipped") != 0:
        sys.exit("convert.js failed: " + read(f"{w.tmp}/skipped")[-500:])
    w.state = dict(line.split("\t", 1) for line in lines(f"{w.tmp}/skipped"))

    def check(units):
        text = w.native(units, marks=True)
        if text is not None:
            bad = set(re.search(r"^BAD (.*)$", text, re.M).group(1).split(","))
            return [(u, "changes-builtins" if str(i) in bad else "ok") for i, u in enumerate(units)]
        if len(units) == 1:
            return [(units[0], "fails in the native shell")]
        h = len(units) // 2
        return check(units[:h]) + check(units[h:])

    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(check, w.batches([u for u in w.paths if u not in w.state], 25)):
            w.state.update(r)
    write(f"{w.dir}/units.tsv", "".join(f"{u}\t{w.state[u]}\t{p}\n" for u, p in w.paths.items()))
    usable = sum(s in ("ok", "changes-builtins") for s in w.state.values())
    print(f"{len(w.paths)} tests, {usable} usable; {w.dir}/units.tsv has the reasons for the others")


def run(w):
    a, failed = w.a, False
    w.load()
    for lane in a.lanes or ["mir"]:
        done_file, result_file = f"{w.dir}/done.{lane}", f"{w.dir}/result.{lane}"
        done = set(read(done_file).split()) if os.path.exists(done_file) else set()
        todo = lambda state: [u for u, s in w.state.items() if s == state and u not in done]
        batches = w.batches(todo("ok"), 20) + w.batches(todo("changes-builtins"), 3)
        if done:
            print(f"{lane}: {len(done)} units were run before; remove {done_file} and {result_file} to start over")
        with cf.ThreadPoolExecutor(a.jobs) as ex, open(done_file, "a") as df, open(result_file, "a") as rf:
            futures = {ex.submit(lambda b=b: list(w.compare(b, lane))): b for b in batches}
            for n, f in enumerate(cf.as_completed(futures), 1):
                for u, kind, detail in f.result():
                    print(kind, u, w.paths[u], detail, sep="\t", file=rf, flush=True)
                print(*futures[f], file=df, flush=True)
                if n % 50 == 0:
                    print(f"{lane}: {n} of {len(batches)} batches", flush=True)
        kinds = collections.Counter(l.split("\t")[0] for l in lines(result_file))
        total = len(read(done_file).split())
        print(f"{lane}: {total} units, {total - sum(kinds.values())} the same as native", *(f"{n} {k}" for k, n in kinds.items()), sep=", ")
        print(f"  {result_file}")
        failed |= bool(kinds.keys() - {"interpreter", "native"})
    return failed


def one(w):
    w.load()
    os.makedirs(f"{w.dir}/one", exist_ok=True)
    want = w.native(w.a.units, keep=True)
    for lane in (w.a.lane, "interp"):
        kind, text = w.snapshot(w.a.units, lane, "cranelift", keep=True)
        same = want and sections(text)[0] == sections(want)[0]
        print(f"{lane}: {kind or 'ran to the end'}, {'same as' if same else 'different from'} native")
        if kind == "compile":
            print(text)
    print(f"files in {w.dir}/one")


def lane_name(s):
    if s not in LANES and not re.fullmatch(r"s\d+", s):
        raise argparse.ArgumentTypeError(f"{s} is not mir, base or s<n>")
    return s


ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
sp = ap.add_subparsers(dest="command", required=True)
for f in (prepare, run, one):
    p = sp.add_parser(f.__name__)
    p.set_defaults(f=f)
    p.add_argument("workdir")
    p.add_argument("--native", required=True, type=os.path.realpath, help="native SpiderMonkey shell of the same engine version")
    if f is not prepare:
        p.add_argument("--build", required=True, type=os.path.realpath, help="NightMonkey build directory")
    if f is not one:
        p.add_argument("-j", "--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 4), help="parallel programs")
    if f is prepare:
        p.add_argument("--sample", type=int, help="use only this many tests, chosen at random")
        p.add_argument("--seed", type=int, default=1, help="seed for the sample and the conversion")
        p.add_argument("tests", nargs="+")
    elif f is run:
        p.add_argument("lanes", nargs="*", type=lane_name, help="mir (default), base, or s<n> for mir with --mir-stress <n>")
    else:
        p.add_argument("lane", type=lane_name)
        p.add_argument("units", nargs="+")
args = ap.parse_args()
os.environ.setdefault("RAYON_NUM_THREADS", "2")
# The Wasm shell has no time zones.
os.environ["TZ"] = "UTC"
# Each program may use 8 GB.
if sys.platform == "linux":
    resource.setrlimit(resource.RLIMIT_DATA, (8 << 30, resource.getrlimit(resource.RLIMIT_DATA)[1]))
with tempfile.TemporaryDirectory(prefix="corpus-") as tmp:
    status = args.f(Work(args, tmp))
sys.exit(1 if status else 0)

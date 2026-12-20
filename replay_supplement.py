"""Build the supplementary theorems, replay every local dependency, and audit the axioms."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SHIFTS = (44, 81, 149, 274, 504, 927)
THEOREMS = ("Tribonacci.six_additional_shifts", "FactorEquality.p_state_input",
            "FactorEquality.quadratic_lower", "FactorEquality.worst_case_lower")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def call(args, env, *, stdin=None):
    p = subprocess.run(args, cwd=ROOT, env=env, text=True, input=stdin,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise SystemExit(f"failed: {' '.join(map(str,args))}")
    return p.stdout


def replay(jobs):
    env = dict(os.environ, LEAN_NUM_THREADS=str(jobs))
    commit = call(["git", "rev-parse", "HEAD"], env).strip()
    print(call(["lake", "build", "+AdditionalShifts", "+FactorEqualityLower"], env), file=sys.stderr)
    modules = ["TribonacciSpec", "WindowCertificate", "WindowRows", "FactorEqualityLower"]
    modules += ["Extra." + f.stem for f in sorted((ROOT / "Extra").glob("*.lean"))]
    modules += ["Instances.Shift" + str(k) for k in SHIFTS]
    modules.append("AdditionalShifts")
    if not (ROOT / "Extra").is_dir():
        raise SystemExit("missing generated row proofs")
    leanpath = call(["lake", "env", "printenv", "LEAN_PATH"], env).strip()
    lean = Path(call(["lake", "env", "which", "lean"], env).strip())
    checker = lean.with_name("leanchecker")
    env.update(LEAN_PATH=leanpath, LEAN_NUM_THREADS="1", PATH=str(lean.parent)+os.pathsep+env["PATH"])
    def check(module):
        log = call([str(checker), "--verbose", module], env)
        if "replaying " + module not in log.splitlines():
            raise SystemExit("missing kernel replay: " + module)
        print("checked " + module, file=sys.stderr, flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(check,modules))
    source = "import AdditionalShifts\nimport FactorEqualityLower\n" + "".join("#print axioms "+t+"\n" for t in THEOREMS)
    audit = call([str(lean), "--stdin"], env, stdin=source)
    axioms = {}
    for name in THEOREMS:
        hit = re.search(r"^'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]$", audit, re.MULTILINE)
        if hit:
            found = {a.strip() for a in hit[1].split(",") if a.strip()}
        elif f"'{name}' does not depend on any axioms" in audit.splitlines():
            found = set()
        else:
            raise SystemExit("missing axiom report for "+name)
        if not found <= ALLOWED:
            raise SystemExit("unexpected axioms for "+name)
        axioms[name] = sorted(found)
    return {"commit": commit, "lean": call([str(lean),"--version"], env).strip(),
            "replayed_modules": modules, "axioms": axioms}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="number of concurrent local kernel replays")
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error("--jobs must be positive")
    print(json.dumps(replay(opts.jobs), indent=2))

"""Rebuild the window certificate in memory and audit the isolated shift-33 target."""
import json
from pathlib import Path
import subprocess
import generate

root = Path(__file__).resolve().parent
n, proof = generate.source(33)
if n != 37 or (root / "Instances/Shift33.lean").read_bytes() != proof.encode():
    raise SystemExit("shift-33 certificate differs")
def call(*args, source=None):
    return subprocess.run(args, input=source, text=True, cwd=root, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
print(call("lake","build","+ShiftSolution"))
mods = ["TribonacciSpec", "WindowCertificate", "Instances.Shift33", "ShiftSolution"]
logs = call("lake","env","leanchecker","--verbose",*mods)
for mod in mods:
    if "replaying " + mod not in logs.splitlines():
        raise SystemExit("not replayed: " + mod)
    print("replayed", mod)
target = "Tribonacci.Shift33.exact_count"
audit = call("lake","env","lean","--stdin", source=f"import ShiftSolution\n#print axioms {target}\n")
if f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in audit.splitlines():
    raise SystemExit(audit)
print(audit)

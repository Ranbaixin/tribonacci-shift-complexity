"""Audit the all-shift theorem and reject changes to its bound and hypotheses."""

import json
import re
import subprocess
from pathlib import Path

roots = json.loads(Path("target.json").read_text())["theorems"]
test = """example (s k : ℕ) (h : 2^k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy s w) : 2*k+5 ≤ n :=
    logarithmic s k h n m ok
example (s k : ℕ) (h : cut k < s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy s w) : 2*k+5 ≤ n :=
    lower s k h n m ok
"""


def check(src, label=None):
    p = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--stdin"],
        input="import Growth\nopen Tribonacci Tribonacci.Growth\n" + src,
        text=True,
        capture_output=True,
        timeout=80,
    )
    output = p.stdout + p.stderr
    if label is None:
        if p.returncode:
            raise ValueError(output[:900])
        return output
    Path(label + ".log").write_text(output)
    if p.returncode != 1 or "type mismatch" not in output.lower():
        raise ValueError(output[:900])
    print("rejected", label, flush=True)


text = check(test + "".join("#print axioms " + n + "\n" for n in roots))
print(text, flush=True)
out = {}
for r in roots:
    m = re.findall(
        "^'" + re.escape(r) + r"' depends on axioms:\s*\[([^\]]+)\]$", text, re.M
    )
    if len(m) != 1 or set(m[0].split(", ")) - {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }:
        raise ValueError(r)
    out[r] = m[0].split(", ")
Path("audit.json").write_text(json.dumps(out, indent=2) + "\n")
check(test.replace("2*k+5", "2*k+6"), "false_bound")
check(test.replace("cut k < s", "cut k ≤ s"), "include_zero")
check(test.replace("shiftedBy s w", "shiftedBy (s+1) w"), "wrong_address")
check(
    test.replace("∀ w, observe", "∀ w, legal Letter.a w = true → observe"), "legal_only"
)

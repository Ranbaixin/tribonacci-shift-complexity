"""Run inside 'lake env' in the pinned checkout. Build in a new directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
spec = json.loads((root / "growth.json").read_text())
modules = spec["modules"]
manifest = json.loads((root / "growth-sha256.json").read_text())


def require(value, why):
    if not value:
        raise RuntimeError(why)


def verify():
    expected = {m + ".lean" for m in modules}
    expected.update(
        (
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "growth.json",
            "GrowthChallenge.lean",
            "GrowthSolution.lean",
            "growth-comparator.json",
            "growth_audit.py",
        )
    )
    require(
        len(set(modules)) == len(modules) == 4 and len(spec["theorems"]) == 5,
        "target scope",
    )
    require(set(manifest) == expected, "source scope")
    for name, digest in manifest.items():
        p = root / name
        require(
            p.resolve(strict=True) == p
            and hashlib.sha256(p.read_bytes()).hexdigest() == digest,
            "changed " + name,
        )
    cfg = json.loads((root / "growth-comparator.json").read_text())
    require(cfg["theorem_names"] == spec["theorems"][:2], "comparison list")
    require(
        not set(modules) & {"GrowthChallenge", "GrowthSolution"},
        "challenge isolation",
    )
    print("Checked", len(expected), "input files")


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument(
        "--compare",
        action="store_true",
        help="also run Lean's comparator and external kernels",
    )
    args = parser.parse_args()
    verify()
    if args.sources_only:
        return
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, "wrong toolchain")
    cache = root / ".lake"
    cache.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="growth-", dir=cache))
    print("Working directory", work, flush=True)
    build = work / "build"
    build.mkdir()
    for name in manifest:
        if (
            name.endswith(".lean")
            or name.endswith(".py")
            or name.endswith("-comparator.json")
        ):
            shutil.copyfile(root / name, work / name)
    shutil.copyfile(root / "growth.json", work / "target.json")
    paths = [
        str(Path(p).resolve())
        for p in os.getenv("LEAN_PATH", "").split(os.pathsep)
        if p
    ]
    os.environ["LEAN_PATH"] = os.pathsep.join([str(build), *paths])
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.environ["RAYON_NUM_THREADS"] = "1"

    def call(*cmd, **kwargs):
        subprocess.run(cmd, cwd=work, check=True, **kwargs)

    def compile_one(m, strict=True):
        print("compiling", m, flush=True)
        options = ["-DwarningAsError=true"] if strict else []
        call("lean", "-j1", *options, "-o", str(build / (m + ".olean")), m + ".lean")

    def replay(block):
        text = subprocess.check_output(
            ["leanchecker", "--verbose", *block],
            cwd=work,
            text=True,
            stderr=subprocess.STDOUT,
        )
        with (work / "kernel.log").open("a") as output:
            output.write(text)
        for m in block:
            require(text.splitlines().count("replaying " + m) == 1, "replay " + m)

    for m in modules:
        compile_one(m)
    replay(modules)
    call("python3", "-IB", "growth_audit.py")
    require(
        json.loads((work / "audit.json").read_text())
        == json.loads((root / "growth-axioms.json").read_text()),
        "axiom report",
    )
    print("Replayed all", len(modules), "solution modules")
    if args.compare:
        names = [
            "Quot",
            "Quot.mk",
            "Quot.lift",
            "Quot.ind",
            *spec["theorems"][:2],
            *(
                "propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd "
                "Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight "
                "String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam "
                "semiOutParam outParam"
            ).split(),
        ]
        for side in ("Solution", "Challenge"):
            mod = "Growth" + side
            compile_one(mod, side == "Solution")
            if side == "Solution":
                replay([mod])
            with (work / (side.lower() + ".ndjson")).open("wb") as stream:
                call("leanexport", mod, "--", *names, stdout=stream)
        call(
            "lake",
            "comparator",
            "--config=growth-comparator.json",
            "--challenge-from-export=" + str(work / "challenge.ndjson"),
            "--solution-from-export=" + str(work / "solution.ndjson"),
        )
    verify()


if __name__ == "__main__":
    run()

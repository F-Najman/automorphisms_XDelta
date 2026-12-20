#!/usr/bin/env python3
"""Replay the complete gonality companion using built copies of Papers 60 and 63."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def lake_paths(root):
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=root, text=True).strip()
    return [str((root / p).resolve()) for p in paths.split(os.pathsep) if p]


def check_reports(output, module="Audit"):
    expected = set(re.findall(r"^#print axioms ([\w.']+)$",
                              (HERE / f"{module}.lean").read_text(), re.M))
    reports = dict(re.findall(r"^'(.*)' depends on axioms:\s*\[([^\]]*)\]", output, re.M))
    for name in re.findall(r"^'(.*)' does not depend on any axioms", output, re.M):
        reports[name] = ""
    if not expected or expected - reports.keys():
        raise SystemExit(f"Missing axiom reports {sorted(expected - reports.keys())}")
    for name, report in reports.items():
        extra = set(map(str.strip, report.split(","))) - ALLOWED - {""}
        if extra:
            raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    print(f"Verified {len(reports)} {module} axiom reports.")


def replay(paper63, work, joint=None):
    # Lean resolves each module root in one directory. The two checkouts may
    # have compiled different subsets of the same pinned TauCeti revision.
    def tauceti_rev(root):
        packages = json.loads((root / "lake-manifest.json").read_text())["packages"]
        return next(pkg["rev"] for pkg in packages if pkg["name"] == "TauCeti")

    if (tauceti_rev(PROJECT) != tauceti_rev(paper63) or
            (PROJECT / "lean-toolchain").read_text().strip() !=
            (paper63 / "lean-toolchain").read_text().strip()):
        raise SystemExit("Both checkouts must use the same Lean and TauCeti revisions.")
    paths = [str(work), *lake_paths(PROJECT), *lake_paths(paper63)]
    if joint is not None:
        paths.insert(1, str(joint.resolve()))
    # Link the compiled IR with each olean: computable definitions in the joint
    # certificates need the specializations stored in the `.ir` files.
    for base in paths[1:]:
        for obj in [*(Path(base) / "TauCeti").rglob("*.olean*"),
                    *(Path(base) / "TauCeti").rglob("*.ir*")]:
            target = work / obj.relative_to(base)
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(obj)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(dict.fromkeys(paths)))
    done = set()

    def build(module):
        root = HERE
        if joint is not None and module.startswith("Check"):
            root = HERE.parent / "ogg-port"
        source = root / f"{module}.lean"
        if module in done or not source.is_file():
            return
        for dep in re.findall(r"^import (\w+)$", source.read_text(), re.M):
            build(dep)
        print(f"Checking {module}", flush=True)
        cmd = ["lean", "-j2", "-s65536", f"--root={root}"]
        if module in {"Audit", "SectionSevenModularity"}:
            result = subprocess.run([*cmd, str(source)], cwd=PROJECT, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout)
            result.check_returncode()
            check_reports(result.stdout, module)
        else:
            subprocess.run([*cmd, "-o", str(work / f"{module}.olean"), str(source)],
                           cwd=PROJECT, env=env, check=True)
        done.add(module)

    build("Audit" if joint is None else "SectionSevenModularity")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper63", type=Path, help="built gonality-density checkout")
    parser.add_argument("--joint", type=Path, help="joint FLT object root from replay-joint.sh")
    args = parser.parse_args()
    with TemporaryDirectory() as output:
        replay(args.paper63.resolve(), Path(output), args.joint)

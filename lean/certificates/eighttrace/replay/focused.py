"""Reconstruct the private source tree and module order for the Section 8 audits.

With --audit-only, run the endpoint audits against the current LEAN_PATH.
With --after-eisen, list the additional public sources for a joint build
which has already checked SectionEightEisenResults and all its imports.
With --corollaries, extend that public plan through Paper60Corollaries.
A fresh plan contains no binaries and never edits the public Lake build.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

TRACE = Path(__file__).resolve().parents[1]
PROJECT = TRACE.parents[1]
FAMILIES = ("level63work", "mixed", "three", "five", "seven", "inert")
IMPORT = re.compile(r"^(?:(?:public|private) )?import (?:all )?([\w.]+)", re.M)


def plan(out, after_eisen=False, corollaries=False):
    after_eisen = after_eisen or corollaries
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise SystemExit(f"Use an empty plan directory: {out}")
    overlays = []
    if not after_eisen:
        # As in the original sequence of builds, later excerpts supersede earlier
        # versions of SectionEightEisenReduction and Paper60.SectionSeven.CM.
        for family, script, args in [
            ("level63work", "focused", [out / "classical"]),
            ("level63work", "joint_focus", [out / "joint"]),
            ("mixed", "focused", [out / "mixed"]),
            ("three", "focused", [out / "joint", out / "three"]),
        ]:
            subprocess.run([sys.executable, "-B", TRACE / family / (script + ".py"), *args],
                           cwd=PROJECT, check=True)

        overlays = [out / d for d in ("classical", "joint", "mixed", "three")]

    sources = {}
    for root in [PROJECT / "companions/ogg-port", PROJECT / "companions/gonality",
                 *(TRACE / f for f in FAMILIES), *overlays]:
        for path in root.rglob("*.lean"):
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            if name != "Endpoints":
                sources[name] = (root, path)

    done, visiting, external = set(), set(), set()
    order = []

    def visit(name):
        if name in done:
            return
        if name in visiting:
            raise ValueError(f"Import cycle at {name}")
        if name not in sources:
            external.add(name)
            return
        visiting.add(name)
        root, path = sources[name]
        for dep in IMPORT.findall(path.read_text()):
            visit(dep)
        order.append((name, root, path))
        visiting.remove(name)
        done.add(name)

    if after_eisen:
        base = "SectionEightEisenResults"
        target = "Paper60Corollaries" if corollaries else "SectionEightOrdersAfterTraces"
        for name in (base, target):
            if name not in sources:
                raise ValueError(f"Missing joint source for {name}")
        visit(base)
        order.clear()
        external.clear()
        visit(target)
    else:
        for family in FAMILIES:
            for module in IMPORT.findall((TRACE / family / "Endpoints.lean").read_text()):
                visit(module)
    flt = {x for x in external if x.startswith(("Definitions.", "Theorems.", "P2M."))}
    (out / "flt-roots").write_text("".join(f"{m}\n" for m in sorted(flt)))
    (out / "lake-targets").write_text("".join(f"+{m}\n" for m in sorted(external - flt)))
    (out / "modules.tsv").write_text("".join(f"{m}\t{root}\t{src}\n" for m, root, src in order))
    print(f"{len(flt)} FLT roots, {len(external - flt)} Lake targets, {len(order)} local modules")


def audit(out):
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Set LEAN_PATH to the focused object directories first")
    out.mkdir(parents=True, exist_ok=True)
    for family in FAMILIES:
        src = TRACE / family / "Endpoints.lean"
        log = out / (family + ".log")
        with log.open("w") as f:
            result = subprocess.run(["lean", "-j2", "-s65536", src], cwd=PROJECT,
                                    stdout=f, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(f"Lean failed. See {log}")
        expected = set(re.findall(r"^#print axioms ([\w.']+)$", src.read_text(), re.M))
        text = log.read_text()
        reports = dict(re.findall(r"^'(.*)' depends on axioms:\s*\[([^\]]*)\]", text, re.M))
        reports.update((n, "") for n in re.findall(
            r"^'(.*)' does not depend on any axioms", text, re.M))
        if not expected or expected - reports.keys():
            raise SystemExit(f"{family} missing reports: {sorted(expected - reports.keys())}")
        for name, report in reports.items():
            extra = set(map(str.strip, report.split(","))) - {
                "", "propext", "Classical.choice", "Quot.sound"}
            if extra:
                raise SystemExit(f"{name} uses unexpected axioms {extra}")
        print(f"{family}: verified {len(expected)} reports", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit-only", action="store_true")
    mode.add_argument("--after-eisen", action="store_true")
    mode.add_argument("--corollaries", action="store_true")
    args = parser.parse_args()
    if args.audit_only:
        audit(args.out.resolve())
    else:
        plan(args.out.resolve(), args.after_eisen, args.corollaries)

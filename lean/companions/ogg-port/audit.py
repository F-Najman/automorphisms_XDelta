#!/usr/bin/env python3
"""Build and audit the Paper 60 companions on the prepared Lean search path."""

import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for companion objects and logs")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{output}{os.pathsep}{os.environ['LEAN_PATH']}")

    sources = {path.stem: path.read_text() for path in root.glob("Check*.lean")}
    graph = {
        module: {name for name in re.findall(r"^import\s+(\S+)", source, re.M) if name in sources}
        for module, source in sources.items()
    }
    audited = 0
    for module in TopologicalSorter(graph).static_order():
        log = output / f"{module}.log"
        print(f"Checking {module}", flush=True)
        with log.open("w") as diagnostics:
            status = subprocess.run(
                ["lean", "-j2", "-s65536", f"--root={root}", "-o", str(output / f"{module}.olean"),
                 str(root / f"{module}.lean")],
                env=env, stdout=diagnostics, stderr=subprocess.STDOUT,
            ).returncode
        if status:
            raise SystemExit(log.read_text())
        expected = set(re.findall(r"^#print axioms (\S+)$", sources[module], re.M))
        diagnostics = log.read_text()
        reports = dict(re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]", diagnostics, re.M))
        reports.update((name, "") for name in
                       re.findall(r"^'(.+)' does not depend on any axioms", diagnostics, re.M))
        missing = {name for name in expected if not any(
            report == name or report.endswith(f".{name}") for report in reports)}
        if missing:
            raise SystemExit(f"Missing axiom report in {log}: {missing}")
        for theorem, report in reports.items():
            unexpected = {name.strip() for name in report.split(",") if name.strip()} - STANDARD_AXIOMS
            if unexpected:
                raise SystemExit(f"{theorem}: unexpected axioms {unexpected} in {log}")
        audited += len(reports)
    print(f"Verified {audited} axiom reports across {len(sources)} companion modules.")


if __name__ == "__main__":
    main()

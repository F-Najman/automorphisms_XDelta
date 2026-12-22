#!/usr/bin/env python3
"""Replay the complete gonality companion using built copies of Papers 60 and 63.

With --joint, also compile the FLT companion modules that it imports, using the joint FLT
objects from replay-joint.sh. With --corollaries, continue through the public Section 8
trace families to Theorem 1.1 and its corollaries (`Paper60Corollaries`), and through the
marked moduli companion (`Paper60Moduli`). Then run the six family audits, `CorollaryAudit`
and the audits in `companions/moduli/audit`. Every axiom report printed by any module may use
only the three standard axioms. Modules are compiled in dependency order, in parallel with -j.
"""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
TRACE = PROJECT / "certificates/eighttrace"
MODULI = HERE.parent / "moduli"
FAMILIES = ("level63work", "mixed", "three", "five", "seven", "inert")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:(?:public|private) )?import (?:all )?([\w.]+)", re.M)


def lake_paths(root):
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=root, text=True).strip()
    return [str((root / p).resolve()) for p in paths.split(os.pathsep) if p]


def check_reports(output, name, source=None):
    """Reject nonstandard axioms. With a source, require a report for each #print axioms."""
    reports = dict(re.findall(r"^'(.*)' depends on axioms:\s*\[([^\]]*)\]", output, re.M))
    for found in re.findall(r"^'(.*)' does not depend on any axioms", output, re.M):
        reports[found] = ""
    for found, report in reports.items():
        extra = set(map(str.strip, report.split(","))) - ALLOWED - {""}
        if extra:
            raise SystemExit(f"{found} uses unexpected axioms {sorted(extra)}")
    if source is not None:
        expected = set(re.findall(r"^#print axioms ([\w.']+)$", source.read_text(), re.M))
        if not expected or expected - reports.keys():
            raise SystemExit(f"{name}: missing axiom reports {sorted(expected - reports.keys())}")
        print(f"Verified {len(reports)} {name} axiom reports.", flush=True)
    return len(reports)


def sources(roots):
    found = {}
    for root in roots:
        for path in root.rglob("*.lean"):
            if path.parent.name == "audit":
                continue
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            if name == "Endpoints":
                continue
            if name in found:
                raise SystemExit(f"{name} has two sources: {found[name][1]} and {path}")
            found[name] = (root, path)
    return found


def replay(paper63, work, joint=None, corollaries=False, jobs=1):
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

    # The first target, and Paper60Moduli, must print their full lists of axiom reports.
    checks = []
    if joint is None:
        known, targets = sources([HERE]), ["Audit"]
    else:
        roots, targets = [HERE.parent / "ogg-port", HERE], ["SectionSevenModularity"]
        if corollaries:
            roots += [TRACE / family for family in FAMILIES] + [MODULI]
            targets += ["Paper60Corollaries", "Paper60Moduli"]
            checks = [*(TRACE / family / "Endpoints.lean" for family in FAMILIES),
                      TRACE / "replay/CorollaryAudit.lean", *sorted((MODULI / "audit").glob("*.lean"))]
        known = sources(roots)

    graph = {}

    def visit(name):
        if name in graph:
            return
        text = known[name][1].read_text()
        graph[name] = tuple(dict.fromkeys(d for d in IMPORT.findall(text) if d in known))
        for dep in graph[name]:
            visit(dep)

    for name in targets:
        visit(name)
    for check in checks:
        for dep in IMPORT.findall(check.read_text()):
            if dep in known:
                visit(dep)

    logs = work / "logs"
    logs.mkdir(parents=True, exist_ok=True)

    def olean(name):
        return work / Path(*name.split(".")).with_suffix(".olean")

    def mtime(path):
        return path.stat().st_mtime_ns if path.is_file() else -1

    def compile_module(name):
        root, source = known[name]
        output = olean(name)
        output.parent.mkdir(parents=True, exist_ok=True)
        partial = output.with_suffix(".partial.olean")
        start, source_time = time.monotonic(), mtime(source)
        with (logs / f"{name}.log").open("w") as log:
            status = subprocess.run(["lean", "-j2", "-s65536", f"--root={root}", "-o",
                                     str(partial), str(source)], cwd=PROJECT, env=env,
                                    stdout=log, stderr=subprocess.STDOUT).returncode
        if status == 0 and mtime(source) != source_time:
            status = 1  # the source changed while Lean ran
        if status == 0:
            partial.replace(output)
        return status, time.monotonic() - start

    order = TopologicalSorter(graph)
    order.prepare()
    ready = deque(order.get_ready())
    running, failed = {}, []
    built = cached = reports = 0
    print(f"Replaying {len(graph)} companion modules with up to {jobs} workers", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or running:
            while ready and len(running) < jobs and not failed:
                name = ready.popleft()
                log = logs / f"{name}.log"
                newest = max([mtime(known[name][1]), *map(mtime, map(olean, graph[name]))])
                if mtime(olean(name)) >= newest and log.is_file():
                    cached += 1
                    reports += check_reports(log.read_text(), name)
                    order.done(name)
                    ready.extend(order.get_ready())
                else:
                    print(f"Checking {name}", flush=True)
                    running[pool.submit(compile_module, name)] = name
            if not running:
                break
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in finished:
                name = running.pop(job)
                status, seconds = job.result()
                output = (logs / f"{name}.log").read_text()
                print(output, end="", flush=True)
                if status:
                    failed.append(name)
                    print(f"FAILED {name} ({seconds:.0f}s, exit {status})", flush=True)
                    continue
                built += 1
                print(f"Built {name} ({seconds:.0f}s)", flush=True)
                source = known[name][1] if name in (targets[0], "Paper60Moduli") else None
                reports += check_reports(output, name, source)
                order.done(name)
                ready.extend(order.get_ready())
    print(f"{built} built, {cached} up to date, {len(failed)} failed", flush=True)
    if failed or order.is_active():
        raise SystemExit(f"Failed: {', '.join(failed) or 'incomplete build'}")

    for check in checks:
        name = str(check.relative_to(PROJECT))
        print(f"Checking {name}", flush=True)
        result = subprocess.run(["lean", "-j2", "-s65536", str(check)], cwd=PROJECT, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, flush=True)
        result.check_returncode()
        reports += check_reports(result.stdout, name, check)
    print(f"All {reports} axiom reports use only {', '.join(sorted(ALLOWED))}.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper63", type=Path, help="built gonality-density checkout")
    parser.add_argument("--joint", type=Path, help="joint FLT object root from replay-joint.sh")
    parser.add_argument("--corollaries", action="store_true",
                        help="with --joint, continue through Paper60Corollaries and the audits")
    parser.add_argument("-j", "--jobs", type=int, default=1)
    parser.add_argument("--work", type=Path,
                        help="keep the objects in this directory and reuse those up to date")
    args = parser.parse_args()
    if args.corollaries and args.joint is None:
        parser.error("--corollaries needs --joint")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.work is not None:
        args.work.mkdir(parents=True, exist_ok=True)
        replay(args.paper63.resolve(), args.work.resolve(), args.joint, args.corollaries, args.jobs)
    else:
        with TemporaryDirectory() as output:
            replay(args.paper63.resolve(), Path(output), args.joint, args.corollaries, args.jobs)

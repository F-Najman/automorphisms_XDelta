#!/usr/bin/env python3
"""Replay FLT modules in dependency order. Run via lake env at the FLT root."""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

IMPORT = re.compile(r"^import[ \t]+(\S+)", re.MULTILINE)
OPTIONS = [
    "-DautoImplicit=false", "-DmaxHeartbeats=4000000",
    "-DsynthInstance.maxHeartbeats=400000", "-Dbackward.isDefEq.respectTransparency.types=false",
]
OUTPUT = Path(os.environ.get("OGG_PORT_OLEAN_DIR", ".lake/build/lib/lean")).resolve()
LOGS = Path(os.environ.get("OGG_PORT_LOG_DIR", ".lake/ogg-port-logs")).resolve()


def module_path(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def import_graph(roots):
    graph = {}

    def visit(name):
        if name in graph:
            return
        text = module_path(name, ".lean").read_text()
        graph[name] = tuple(dep for dep in IMPORT.findall(text)
                            if module_path(dep, ".lean").is_file())
        for dependency in graph[name]:
            visit(dependency)

    for name in roots:
        visit(name)
    return graph


def object_time(name):
    path = OUTPUT / module_path(name, ".olean")
    return path.stat().st_mtime_ns if path.is_file() else -1


def build_module(name):
    source = module_path(name, ".lean")
    output = OUTPUT / module_path(name, ".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    log = LOGS / f"{name}.log"
    start = time.monotonic()
    source_time = source.stat().st_mtime_ns
    with TemporaryDirectory(dir=output.parent) as tmp, log.open("w") as diagnostics:
        temporary = Path(tmp) / output.name
        command = ["lean", "-j2", "-s65536", *OPTIONS, "-o", str(temporary), str(source)]
        status = subprocess.run(command, stdout=diagnostics, stderr=subprocess.STDOUT).returncode
        if status == 0:
            if source.stat().st_mtime_ns != source_time:
                diagnostics.write(f"{source} changed while Lean ran. Replay this module.\n")
                status = 1
            else:
                temporary.replace(output)
    return status, log, time.monotonic() - start


def replay(graph, jobs, deferred):
    order = TopologicalSorter(graph)
    order.prepare()
    ready = deque(order.get_ready())
    failed = set()
    blocked = set()
    running = {}
    built = cached = 0

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or running:
            while ready and len(running) < jobs:
                name = ready.popleft()
                dependencies = graph[name]
                if name in deferred or any(dep in failed or dep in blocked for dep in dependencies):
                    blocked.add(name)
                    order.done(name)
                else:
                    source_time = module_path(name, ".lean").stat().st_mtime_ns
                    imports_time = max(map(object_time, dependencies), default=0)
                    if object_time(name) >= max(source_time, imports_time):
                        cached += 1
                        order.done(name)
                    else:
                        running[pool.submit(build_module, name)] = name
                ready.extend(order.get_ready())

            if running:
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for job in finished:
                    name = running.pop(job)
                    status, log, seconds = job.result()
                    if status:
                        failed.add(name)
                        print(f"FAILED {name} ({seconds:.1f}s, exit {status}) {log}", flush=True)
                    else:
                        built += 1
                        print(f"Built {name} ({seconds:.1f}s)", flush=True)
                    order.done(name)
                ready.extend(order.get_ready())

    print(f"{built} built, {cached} up to date, {len(failed)} failed, {len(blocked)} blocked")
    return int(bool(failed or blocked))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("-j", "--jobs", type=int, default=8)
    parser.add_argument("--list", action="store_true", help="print the FLT import closure")
    parser.add_argument("--defer", action="append", default=[], metavar="MODULE",
                        help="report this module as blocked during a partial replay")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    graph = import_graph(args.modules)
    if unknown := set(args.defer) - graph.keys():
        parser.error(f"deferred modules outside the closure: {', '.join(sorted(unknown))}")
    if args.list:
        print("\n".join(graph))
        return 0
    if not os.environ.get("LEAN_PATH"):
        parser.error("run with lake env in the prepared FLT checkout")

    os.environ["LEAN_PATH"] = f"{OUTPUT}{os.pathsep}{os.environ['LEAN_PATH']}"
    OUTPUT.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(parents=True, exist_ok=True)
    with (OUTPUT / ".ogg-port.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        print(f"Replaying {len(graph)} FLT modules with up to {args.jobs} workers", flush=True)
        return replay(graph, args.jobs, set(args.defer))


if __name__ == "__main__":
    raise SystemExit(main())

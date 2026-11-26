#!/usr/bin/env python3
"""Run a selected JSP-000411 dependency graph with resumable Lean checks."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import ctypes
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import threading
import time


LEAN_COMMIT = "470d5ce1400764999581fd26d5d72b00d990b0f4"
MATHLIB_COMMIT = "c55e6e786f49471c72fbddbec5415808896aec1e"
TERMINAL = "Section12JSP000411ExactAttainedC60RegularGraft"
TERMINAL_SHA256 = "3f41a390ea4d7b4e01a82a8544ac5d88a14ee984bca0a40628e549c3e8701e3e"
GOALS = {
    "Erdos513.jsp000411_exact_value_c60_regular_graft",
    "Erdos513.FC513.jsp000411_canonical_exact_attained_c60_regular_graft",
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
RETRY_ALLOCATOR_MIB = 4300
COMMIT_MARGIN_MIB = 1024
IMPORT_READ_RETRIES = 2
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
BAD_DIAGNOSTIC = re.compile(r"\berror:|sorryAx|declaration uses .sorry.|Lean\.(trustCompiler|ofReduceBool)")
AXIOMS = re.compile(r"(?m)^'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
IMPORT_OBJECT_READ_ERROR = re.compile(
    r"(?m)^.*:\d+:\d+: error: failed to read file '([^'\r\n]+\.olean(?:\.private|\.server)?)'[ \t\r]*$"
)


class ImportObjectReadError(RuntimeError):
    """Lean could not read an existing compiled dependency."""


def digest(raw):
    return sha256(raw).hexdigest()


def atomic_json(path, record):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(record, sort_keys=True) + "\n", encoding="utf-8")
    tmp.replace(path)


def available_memory_mib():
    if os.name == "nt":
        class MemoryStatus(ctypes.Structure):
            _fields_ = [("length", ctypes.c_uint32), ("load", ctypes.c_uint32),
                        ("total", ctypes.c_uint64), ("available", ctypes.c_uint64),
                        ("commit_limit", ctypes.c_uint64), ("commit_available", ctypes.c_uint64),
                        ("remaining_fields", ctypes.c_uint64 * 3)]

        status = MemoryStatus()
        status.length = ctypes.sizeof(status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        return status.available // 2**20, status.commit_available // 2**20
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) // 1024, None
    raise ValueError("MemAvailable is missing from /proc/meminfo")


def can_start_worker(min_free, idle_min_free, active, allocator_cap, low_memory_jobs=1):
    if not min_free:
        return True
    physical, commit = available_memory_mib()
    required_commit = allocator_cap * (active + 1) + COMMIT_MARGIN_MIB
    if commit is not None and commit < required_commit:
        return False
    return physical >= min_free or (idle_min_free > 0 and physical >= idle_min_free and active < low_memory_jobs)


def temporary_import_error(transcript):
    files = IMPORT_OBJECT_READ_ERROR.findall(transcript)
    return bool(files) and all(Path(path).is_file() for path in files)


def ordered(modules, root):
    completed = set()
    active = set()
    result = []

    def visit(name):
        if name in completed or name not in modules:
            return
        if name in active:
            raise ValueError(f"cyclic source dependencies at {name}")
        if not re.fullmatch(r"[A-Za-z0-9_]+", name):
            raise ValueError(f"unexpected module name {name}")
        active.add(name)
        for dep in modules[name]["imports"]:
            visit(dep)
        active.remove(name)
        completed.add(name)
        result.append(name)

    visit(root)
    return result


def replay(selection, source_root, output, lean, jobs, memory, database, stop_file,
           min_free, idle_min_free=0, low_memory_jobs=1):
    selection_bytes = selection.read_bytes()
    graph = json.loads(selection_bytes)
    root, modules = graph["root"], graph["modules"]
    order = ordered(modules, root)
    if root not in modules:
        raise SystemExit(f"selected source for {root} is missing")
    if root == TERMINAL and modules[root]["sha256"] != TERMINAL_SHA256:
        raise SystemExit("The selected terminal source differs from the original statement checkpoint")
    version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    mathlib = subprocess.check_output(
        ["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], encoding="utf-8"
    ).strip()
    if LEAN_COMMIT not in version or mathlib != MATHLIB_COMMIT or not os.getenv("LEAN_PATH"):
        raise SystemExit("Use lake env from JSP-000411 with the pinned Lean and Mathlib")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(output) + os.pathsep + os.environ["LEAN_PATH"])
    for folder in ("Erdos513", "logs", "receipts"):
        (output / folder).mkdir(parents=True, exist_ok=True)
    sources = threading.local()
    if database:
        (source_root / "Erdos513").mkdir(parents=True, exist_ok=True)
    allocator_cap = max(memory, RETRY_ALLOCATOR_MIB)

    def objects(name):
        return {ext: digest((output / "Erdos513" / (name + ext)).read_bytes()) for ext in SUFFIXES}

    def compile_one(name, stamp):
        rec = output / "receipts" / (name + ".json")
        if rec.is_file():
            previous = json.loads(rec.read_bytes())
            log = output / "logs" / previous["log"]
            if previous["key"] == stamp and log.is_file() and digest(log.read_bytes()) == previous["log_sha256"]:
                try:
                    if objects(name) == previous["objects"]:
                        return previous, True
                except FileNotFoundError:
                    pass

        source = source_root / "Erdos513" / (name + ".lean")
        if database and (not source.is_file() or digest(source.read_bytes()) != modules[name]["sha256"]):
            if not hasattr(sources, "db"):
                sources.db = sqlite3.connect(database)
            row = sources.db.execute("SELECT body FROM content WHERE hash = ?", (modules[name]["sha256"],)).fetchone()
            if not row or digest(row[0]) != modules[name]["sha256"]:
                raise ValueError(f"selected source missing or corrupt in index: {name}")
            source.write_bytes(row[0])
        if digest(source.read_bytes()) != modules[name]["sha256"]:
            raise ValueError(f"selected source hash differs for {name}")
        target = output / "Erdos513" / (name + ".olean")
        limit = allocator_cap if name == "Section8APNorm" else memory
        for cap in dict.fromkeys((limit, allocator_cap)):
            log = output / "logs" / f"{name}.{time.time_ns()}.log"
            with log.open("xb") as out:
                status = subprocess.run(
                    [lean, "-j1", f"-M{cap}", f"--root={source_root}", "-o", str(target), str(source)],
                    env=env, stdout=out, stderr=subprocess.STDOUT,
                ).returncode
            raw = log.read_bytes()
            transcript = raw.decode("utf-8", errors="replace")
            if status == 0 or "excessive memory consumption" not in transcript:
                break
        axioms = {theorem: sorted(item.strip() for item in items.split(",") if item.strip())
                  for theorem, items in AXIOMS.findall(transcript)}
        if status and temporary_import_error(transcript):
            raise ImportObjectReadError(f"Lean status {status}: {log}")
        if (status or BAD_DIAGNOSTIC.search(transcript)
                or any(set(items) - STANDARD_AXIOMS for items in axioms.values())):
            raise RuntimeError(f"Lean status {status}: {log}")
        if name == TERMINAL and any(set(axioms.get(goal, [])) != STANDARD_AXIOMS for goal in GOALS):
            raise RuntimeError(f"missing exact-result axiom output: {log}")
        result = dict(key=stamp, source=modules[name]["sha256"], log=log.name, exit_code=0,
                      log_sha256=digest(raw), objects=objects(name), axioms=axioms)
        atomic_json(rec, result)
        return result, False

    downstream = {name: [] for name in order}
    remaining = {name: len(modules[name]["imports"]) for name in order}
    for name in order:
        for dep in modules[name]["imports"]:
            if dep in downstream:
                downstream[dep].append(name)
    ready = [name for name in reversed(order) if not remaining[name]]
    completed, failed, running = {}, {}, {}
    retries, retry_counts = [], {}
    fresh = 0
    print(f"Starting replay for {root}, {len(order)} selected modules, {jobs} workers", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        while ready or retries or running:
            stopping = stop_file and stop_file.exists()
            if stopping and not running:
                break
            while not stopping and (ready or retries) and len(running) < jobs:
                if running and (retries or any(name in retry_counts for name in running.values())):
                    break
                if not can_start_worker(min_free, idle_min_free, len(running), allocator_cap, low_memory_jobs):
                    break
                queue = retries if retries else ready
                if running and (queue[-1] == "Section8APNorm" or "Section8APNorm" in running.values()):
                    break
                name = queue.pop()
                if name in retry_counts:
                    time.sleep(2 * retry_counts[name])
                imports = modules[name]["imports"]
                key_parts = [version, mathlib, name, modules[name]["sha256"]]
                key_parts += [completed[dep]["key"] for dep in imports]
                stamp = digest(":".join(key_parts).encode())
                running[workers.submit(compile_one, name, stamp)] = name
            if not running:
                time.sleep(3)
                continue
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in finished:
                name = running.pop(job)
                try:
                    receipt, reused = job.result()
                except (OSError, RuntimeError, ValueError) as exc:
                    retriable = isinstance(exc, ImportObjectReadError) or getattr(exc, "winerror", None) == 1455
                    if retriable and retry_counts.get(name, 0) < IMPORT_READ_RETRIES:
                        retry_counts[name] = retry_counts.get(name, 0) + 1
                        retries.append(name)
                        print(f"RETRY {name} ({retry_counts[name]}/{IMPORT_READ_RETRIES}): {exc}", flush=True)
                        continue
                    failed[name] = str(exc)
                    print(f"FAILED {name}: {exc}", flush=True)
                    continue
                completed[name] = receipt
                fresh += not reused
                if not reused or len(completed) % 100 == 0:
                    print(f"{len(completed)}/{len(order)} {'reused' if reused else 'checked'} {name}", flush=True)
                for child in downstream[name]:
                    remaining[child] -= 1
                    if not remaining[child]:
                        ready.append(child)
    summary = dict(toolchain=version, mathlib=mathlib, root=root, selection_sha256=digest(selection_bytes),
                   root_receipt=completed.get(root), checked=len(completed), fresh=fresh,
                   selected=len(order), failed=failed, stopped=bool(stop_file and stop_file.exists()),
                   workers=jobs, initial_allocator_mib=memory, min_free_mib=min_free,
                   idle_min_free_mib=idle_min_free, low_memory_workers=low_memory_jobs,
                   transient_import_retries=sum(retry_counts.values()))
    atomic_json(output / "summary.json", summary)
    print(f"{len(completed)}/{len(order)} modules verified, {fresh} fresh, {len(failed)} failed", flush=True)
    return 0 if root in completed else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selection", type=Path)
    parser.add_argument("--source-root", type=Path)
    parser.add_argument("--database", type=Path, help="materialize selected source bytes from this SQLite index on demand")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--stop-file", type=Path, help="drain the current checks and exit when this file appears")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=1)
    parser.add_argument("--memory", type=int, default=2600)
    parser.add_argument("--min-free-mib", type=int, default=0, help="minimum available RAM before admitting another worker")
    parser.add_argument("--idle-min-free-mib", type=int, default=0,
                        help="lower RAM threshold for admitting workers at reduced concurrency")
    parser.add_argument("--low-memory-jobs", type=int, default=1,
                        help="worker limit when available RAM is below the normal threshold")
    args = parser.parse_args()
    if args.min_free_mib < 0 or not 0 <= args.idle_min_free_mib <= args.min_free_mib:
        parser.error("idle-min-free-mib must be between zero and min-free-mib")
    if not 1 <= args.low_memory_jobs <= args.jobs:
        parser.error("low-memory-jobs must be between one and jobs")
    return replay(args.selection.resolve(), (args.source_root or args.selection.parent).resolve(),
                  args.output.resolve(), args.lean, args.jobs, args.memory, args.database, args.stop_file,
                  args.min_free_mib, args.idle_min_free_mib, args.low_memory_jobs)


if __name__ == "__main__":
    raise SystemExit(main())

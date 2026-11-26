#!/usr/bin/env python3
"""Record a completed replay against the Git-saved C60 source archive."""

import argparse
from pathlib import Path
import json
import tarfile

from replay_c60 import (
    AXIOMS, BAD_DIAGNOSTIC, GOALS, LEAN_COMMIT, MATHLIB_COMMIT, STANDARD_AXIOMS,
    SUFFIXES, TERMINAL, TERMINAL_SHA256, atomic_json, digest, ordered,
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("checkpoint", type=Path)
    args = parser.parse_args()
    summary = json.loads((args.build / "summary.json").read_bytes())
    terminal = summary.get("root_receipt")
    if (summary["root"] != TERMINAL or not terminal or terminal["exit_code"] != 0
            or terminal["source"] != TERMINAL_SHA256 or summary["failed"]
            or summary["checked"] != summary["selected"]):
        raise SystemExit("Both original endpoint declarations must pass before recording a full result")
    if summary["mathlib"] != MATHLIB_COMMIT or LEAN_COMMIT not in summary["toolchain"]:
        raise ValueError("replay toolchain or Mathlib revision differs")
    archive_path = args.checkpoint / "c60-compatible-git-source.tar.xz"
    archive_receipt = json.loads((args.checkpoint / "SOURCE-RECEIPT.json").read_bytes())
    if digest(archive_path.read_bytes()) != archive_receipt["archive_sha256"]:
        raise ValueError("source archive SHA-256 differs")
    with tarfile.open(archive_path, mode="r|*") as archive:
        first = next(iter(archive))
        if first.name != "SELECTION.json":
            raise ValueError("source archive lacks its leading selection")
        selection = json.load(archive.extractfile(first))
    nodes = selection["modules"]
    keys = {}
    for name in ordered(nodes, selection["root"]):
        row = nodes[name]
        fields = [summary["toolchain"], summary["mathlib"], name, row["sha256"]]
        keys[name] = digest(":".join(fields + [keys[n] for n in row["imports"]]).encode())
    if keys.get(TERMINAL) != terminal["key"] or len(keys) != summary["checked"]:
        raise ValueError("the terminal receipt is for a different source graph")
    log_name = terminal["log"]
    if Path(log_name).name != log_name:
        raise ValueError("invalid compiler log path")
    log = (args.build / "logs" / log_name).read_bytes()
    text = log.decode("utf-8")
    lines = AXIOMS.findall(text)
    named = {name: {item.strip() for item in axioms.split(",") if item.strip()} for name, axioms in lines}
    objects = {ext: digest((args.build / "Erdos513" / (TERMINAL + ext)).read_bytes()) for ext in SUFFIXES}
    if (digest(log) != terminal["log_sha256"] or BAD_DIAGNOSTIC.search(text)
            or any(named.get(goal) != STANDARD_AXIOMS for goal in GOALS)
            or objects != terminal["objects"]):
        raise ValueError("the final log, axiom output or compiled objects do not match the terminal receipt")
    (args.checkpoint / "C60-TERMINAL.log").write_bytes(log)
    atomic_json(args.checkpoint / "C60-LEAN-RESULT.json", dict(summary, source_archive=archive_receipt))
    print(f"Verified full JSP-000411 replay and recorded both theorem declarations after {len(keys)} Lean checks")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

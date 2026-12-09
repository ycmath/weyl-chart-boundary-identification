#!/usr/bin/env python3
"""Compile the core lemmas and record the actual kernel/axiom result.

Usage: python3 verify_lean.py --lean /path/to/lean
No packages are installed, no network is used, and no repository is changed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default=shutil.which("lean"))
    args = parser.parse_args()
    if not args.lean:
        parser.error("Lean is not on PATH; supply --lean /path/to/lean")
    base = Path(__file__).resolve().parent
    source = base / "MultiHadamardCore.lean"
    version = subprocess.run([args.lean, "--version"], capture_output=True,
                             text=True, check=True).stdout.strip()
    run = subprocess.run([args.lean, source.name], cwd=base,
                         capture_output=True, text=True)
    output = run.stdout + run.stderr
    (base / "axcheck.log").write_text(output, encoding="utf-8")
    rows = []
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if match:
            axioms = [] if match.group(3) is None else match.group(3).split(", ")
            rows.append({"theorem": match.group(1), "axioms": axioms})
    forbidden = {"sorryAx", "Classical.choice", "Lean.ofReduceBool"}
    bad = [row for row in rows if forbidden.intersection(row["axioms"])]
    declared = len(re.findall(r"^theorem\s+", source.read_text(), re.M))
    passed = run.returncode == 0 and not bad and len(rows) == declared
    result = {
        "status": "PASS" if passed else "FAIL",
        "lean_version": version,
        "source": source.name,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "exit_code": run.returncode,
        "declared_theorems": declared,
        "audited_theorems": len(rows),
        "axiom_free_theorems": sum(not row["axioms"] for row in rows),
        "forbidden_axiom_dependencies": bad,
        "theorems": rows,
        "scope": "Core identities only; full rank, circuit, observation, gauge and query theorems remain written proofs/formalization candidates.",
        "original_paper_toolchain": "leanprover/lean4:v4.35.0",
        "original_toolchain_tested": False,
    }
    (base / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "theorems"}, indent=2))
    if not passed:
        print(output, file=sys.stderr)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())

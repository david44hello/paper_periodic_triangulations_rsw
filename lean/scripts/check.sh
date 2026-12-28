#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

for file in lean-toolchain lakefile.toml lake-manifest.json PercolationRSW.lean \
            RegistryChallenge.lean RegistrySolution.lean comparator.json PrintAxioms.lean; do
    if [[ ! -s "$file" ]]; then
        printf 'Missing or empty file %s\n' "$file" >&2
        exit 1
    fi
done

python3 - <<'PY'
import json
import os
from pathlib import Path
import re

target = "PercolationRSW.theorem_1_1_with_corridors"
allowed = {"propext", "Classical.choice", "Quot.sound"}
config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
if (config.get("theorem_names") != [target] or config.get("definition_names") != []
        or config.get("challenge_module") != "RegistryChallenge"
        or config.get("solution_module") != "RegistrySolution"
        or set(config.get("permitted_axioms", [])) != allowed):
    raise SystemExit("Unexpected comparison targets or axiom permissions in comparator.json")

# Ignore strings and comments. Block comments may nest.
delimiter = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
block = re.compile(r'/-|-/')

def source(path):
    text = path.read_text(encoding="utf-8")
    result = []
    pos = 0
    while True:
        mark = delimiter.search(text, pos)
        if not mark:
            return "".join(result) + text[pos:]
        result.append(text[pos:mark.start()])
        pos = mark.end()
        depth = int(mark.group() == "/-")
        while depth:
            end = block.search(text, pos)
            if not end:
                raise SystemExit(f"Unclosed comment in {path}")
            depth += 1 if end.group() == "/-" else -1
            pos = end.end()
        result.append(" " + "\n" * text.count("\n", mark.start(), pos))

forbidden = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|unsafe|partial|"
    r"extern|implemented_by|skipKernelTC|csimp|axiom)\b"
    r"|^[ \t]*(?:(?:public|private|protected|noncomputable)\s+)*(?:axioms|constants?)\b", re.M)
count = 0
for folder, dirs, files in os.walk("."):
    dirs[:] = [d for d in dirs if d not in {".git", ".lake"}]
    for name in sorted(files):
        if not name.endswith(".lean"):
            continue
        path = Path(folder) / name
        code = source(path)
        if path == Path("RegistryChallenge.lean"):
            # The only open proof belongs to the named theorem.
            declarations = re.findall(r"^\s*(?:theorem|lemma)\s+(\S+)", code, re.M)
            code, holes = re.subn(r":=\s*by\s+sorry(?=\s+end\s+PercolationRSW\s*$)", "", code)
            if declarations != [target.split(".")[-1]] or holes != 1:
                raise SystemExit("Expected one open proof in RegistryChallenge.lean")
        hit = forbidden.search(code)
        if hit:
            line = code.count("\n", 0, hit.start()) + 1
            raise SystemExit(f"{path}:{line} unexpected token {hit.group().strip()}")
        count += 1
print(f"Scanned {count} Lean files, allowing one open proof in RegistryChallenge.lean.")
PY

lake build PercolationRSW RegistrySolution RegistryChallenge

python3 - <<'PY'
import json
from pathlib import Path
import re
import subprocess

config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
target, = config["theorem_names"]
audit = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"],
                       stdout=subprocess.PIPE, encoding="utf-8")
print(audit.stdout, end="")
if audit.returncode:
    raise SystemExit(audit.returncode)
reports = re.findall(
    r"^'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    audit.stdout, re.M)
if len(reports) != 1 or reports[0][0] != target:
    raise SystemExit(f"Expected exactly one axiom report for {target}")
used = {name.strip() for name in reports[0][1].split(",") if name.strip()}
extra = used.difference(config["permitted_axioms"])
if extra:
    raise SystemExit(f"Unexpected axioms for {target} {sorted(extra)}")
PY

echo "PASS Build, source scan and axiom audit."

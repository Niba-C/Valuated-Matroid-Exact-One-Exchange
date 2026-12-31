#!/bin/sh
# Replay an exact, named set of theorem declarations through bundled independent kernels.
# Usage: from the project root, with the pinned Lean toolchain on PATH:
#   sh scripts/check-external.sh ACZ output-directory ACZ.theoremName [ACZ.otherName ...]
set -eu
if [ "$#" -lt 3 ]; then
  echo "usage: $0 MODULE OUTPUT_DIR DECLARATION ..." >&2
  exit 2
fi
module=$1
out=$2
shift 2
mkdir -p "$out"
out=$(cd "$out" && pwd)
printf '%s\n' "$@" > "$out/declarations.txt"
lake env leanexport "$module" -- "$@" > "$out/proof.ndjson" 2> "$out/export.log"
test -s "$out/proof.ndjson"
wc -lc "$out/proof.ndjson" > "$out/export-size.txt"
# Use a strict 3-axiom allowlist; fail on any extra axiom in the export.
# Python quotes even spaces in the local absolute output path correctly.
python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
p=Path(sys.argv[1])
cfg={"export_file_path": str(p/"proof.ndjson"), "use_stdin":False,
     "permitted_axioms":["propext","Classical.choice","Quot.sound"],
     "unpermitted_axiom_hard_error":True,
     "nat_extension":True,"string_extension":True,"print_success_message":True}
(p/"nanoda.json").write_text(json.dumps(cfg,indent=2)+"\n")
PY
nanoda_bin "$out/nanoda.json" > "$out/nanoda.log" 2>&1
con-ron --verified --jobs=2 "$out/proof.ndjson" > "$out/con-ron.log" 2>&1
cat "$out/nanoda.log" "$out/con-ron.log"
printf 'Named theorem export and both independent checker subprocesses exited zero.\n'

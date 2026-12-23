#!/usr/bin/env bash
# The optional --fresh flag includes the imported Lean and Mathlib modules.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
python3 -I code/audit_sample.py
python3 -I code/audit18.py
python3 -I code/test_audit.py
cd lean
lean --version
lake build Erdos84
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false Check.lean | tee "$log"
python3 - "$log" <<'PY'
import re
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    got = re.findall(r"'(.*?)' depends on axioms: \[(.*?)\]", source.read())
expected = {
    "Erdos84.spectrum_map",
    "Erdos84.spectrum_comap",
    "Erdos84.exists_minimal",
    "Erdos84.forced_length",
    "Erdos84.edge_coverage",
    "Erdos84.exists_pinned",
    "Erdos84.exists_oriented",
    "Erdos84.normal_form",
    "Erdos84.preserves_rotation",
    "Erdos84.preserves_reflection",
    "Erdos84.Normal.lex",
    "Erdos84.Normal.column_order",
    "Erdos84.Normal.support_prefix",
    "Erdos84.cuts_iff",
    "Erdos84.encode",
    "Erdos84.decode",
    "Erdos84.encoding_iff",
    "Erdos84.prefix_guards",
    "Erdos84.distinct_models",
    "Erdos84.exact_family",
}
if {name for name, _ in got} != expected:
    raise SystemExit("Missing conclusion in the axiom report")
for name, axioms in got:
    if not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms in " + name)
print("Axiom lists checked.")
PY
lake env leanchecker -v Erdos84
echo "Replay of all local modules passed."
if [[ "${1:-}" = --fresh ]]; then
  lake env leanchecker --fresh -v Erdos84
  echo "Transitive replay passed."
fi

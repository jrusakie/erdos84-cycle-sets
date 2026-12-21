#!/bin/bash
# Self-consistency checks: each optional constraint switched off in turn
# (n <= 13), and all of them at once without the union closure (n <= 12).
# Every run must give exactly the same families as the reference run.
# Usage: ./validate.sh [REFERENCE_RUN_DIR]   (default runs/dev)
set -u
cd "$(dirname "$0")"
REF=${1:-runs/dev}
PY=../.venv/bin/python

run() {
  local name=$1 nmax=$2
  shift 2
  local d=runs/val_$name
  mkdir -p "$d"
  rm -f "$d"/R*.txt "$d"/log*.tsv "$d"/summary.tsv
  local t0=$SECONDS
  nice -n 10 ./rn --to "$nmax" --dir "$d" --progress 0 "$@" >/dev/null 2>"$d/stderr.txt"
  echo "== $name ($*), n <= $nmax, wall $((SECONDS - t0)) s"
  awk -F'\t' '!/^#/ {printf "   n=%s cpu=%ss", $1, $8} END {print ""}' "$d/summary.tsv"
  $PY -I compare_runs.py "$REF" "$d" 3 "$nmax" | tail -1
}

run nounion 13 --no-union
run nominimal 13 --no-minimal
run nocover 13 --no-cover
run nodihedral 13 --no-dihedral
run noext 13 --no-ext
run noorient 13 --no-orient
run nocard 13 --no-card
run noparity 13 --no-parity
run noeager 13 --eager 0
run noears 13 --no-ears
run images 13 --images
run plain 12 --no-union --no-minimal --no-cover --no-dihedral --no-ext --no-orient --no-card \
  --no-parity --eager 0 --no-ears

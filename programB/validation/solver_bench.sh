#!/bin/bash
# MiniSat vs Glucose on the slowest n=15 candidates (150 s limit per run).
cd "$(dirname "$0")/.."
for set in 4,6,8,9,10 4,6,8,10,11,12 3,4,6,8,10,11,12 4,6,8,9,10,12; do
  for bin in rn rn_glucose; do
    printf '%-20s %-11s ' "$set" "$bin"
    out=$(timeout 150 nice -n 10 ./$bin --n 15 --set $set "$@" | grep REALISABLE | sed 's/.*: //')
    echo "${out:-TIMEOUT (150 s)}"
  done
done

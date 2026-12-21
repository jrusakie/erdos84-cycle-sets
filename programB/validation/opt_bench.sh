#!/bin/bash
# Effect of each optional constraint (rn_glucose, n=15, 90 s limit per run).
cd "$(dirname "$0")/.."
for set in 4,6,8,10,11,12 4,6,8,9,10,12; do
  for opts in "" "--no-minimal" "--no-cover" "--no-dihedral" "--no-ext" "--no-orient" "--no-ears" "--eager 3" "--eager 5" "--no-card"; do
    printf '%-16s %-14s ' "$set" "${opts:-default}"
    out=$(timeout 90 nice -n 10 ./rn_glucose --n 15 --set $set $opts | grep REALISABLE | sed 's/.*: //')
    echo "${out:-TIMEOUT (90 s)}"
  done
done

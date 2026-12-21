#!/bin/bash
# Re-decides without the parity lemma every candidate that the lemma ruled
# out without a SAT call (decision UNSAT with rounds = 0 in RUN/log<N>.tsv).
# Each one must come out NOT REALISABLE with --no-parity. The candidates of
# log<N>.tsv are not in R(N-1), so the cover constraint is valid for them.
# Usage: validation/parity_nolemma_check.sh RUN N [BINARY] [SECONDS_PER_CANDIDATE]
#        (default BINARY rn_glucose, default limit 600 s)
set -u
cd "$(dirname "$0")/.."
RUN=$1
N=$2
BIN=${3:-rn_glucose}
LIMIT=${4:-600}
total=0 bad=0 timeouts=0 cpu=0 slowest=0 slowest_set=
while IFS= read -r set; do
  total=$((total + 1))
  out=$(timeout "$LIMIT" nice -n 10 "./$BIN" --n "$N" --set "$set" --no-parity | grep "REALISABLE")
  case "$out" in
    *"NOT REALISABLE"*)
      t=$(echo "$out" | sed 's/.*cpu=\([0-9.]*\)s.*/\1/')
      cpu=$(echo "$cpu + $t" | bc)
      if [ "$(echo "$t > $slowest" | bc)" = 1 ]; then slowest=$t; slowest_set=$set; fi
      ;;
    *REALISABLE*)
      bad=$((bad + 1))
      echo "REALISABLE without the lemma: {$set}: $out"
      ;;
    *)
      timeouts=$((timeouts + 1))
      echo "TIMEOUT ($LIMIT s) OR ERROR: {$set}"
      ;;
  esac
done < <(awk -F'\t' '!/^#/ && $4 == "UNSAT" && $5 == 0 {gsub(/[{}]/, "", $3); print $3}' "$RUN/log$N.tsv")
echo "n=$N: $total candidates ruled out by the lemma, re-decided with $BIN --no-parity:" \
  "$((total - bad - timeouts)) not realisable, $bad realisable, $timeouts timeouts or errors;" \
  "cpu ${cpu} s, slowest {$slowest_set} ${slowest} s"
if [ "$bad" -eq 0 ] && [ "$timeouts" -eq 0 ]; then echo "LEMMA CHECK OK"; else echo "LEMMA CHECK FAILED"; fi

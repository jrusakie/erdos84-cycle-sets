#!/bin/bash
# Builds MiniSat (official repository, pinned commit, syntax-only
# compatibility patch for current compilers) and the programs of this
# directory: rn (the R(n) computation), cstest (self-test of the cycle
# routines) and brute (exhaustive check for n <= 8).
set -euo pipefail
cd "$(dirname "$0")"

MINISAT_REPO=https://github.com/niklasso/minisat.git
MINISAT_COMMIT=37dc6c67e2af26379d88ce349eb9c4c6160e8543
CXX=${CXX:-clang++}
FLAGS="-std=c++17 -O3 -DNDEBUG -D__STDC_LIMIT_MACROS -D__STDC_FORMAT_MACROS -Wall -Wno-unused-parameter"

if [ ! -d minisat/.git ]; then
  git clone "$MINISAT_REPO" minisat
fi
if [ "$(git -C minisat rev-parse HEAD)" != "$MINISAT_COMMIT" ]; then
  git -C minisat checkout -q "$MINISAT_COMMIT"
fi
# Apply the compatibility patch unless it is already applied.
if git -C minisat apply --reverse --check ../minisat-compat.patch 2>/dev/null; then
  echo "minisat: compatibility patch already applied"
else
  git -C minisat apply ../minisat-compat.patch
  echo "minisat: compatibility patch applied"
fi

mkdir -p build
for f in core/Solver utils/System utils/Options; do
  nice -n 10 $CXX $FLAGS -Wno-everything -Iminisat -c "minisat/minisat/$f.cc" \
    -o "build/minisat_$(basename $f).o"
done
MINISAT_OBJS="build/minisat_Solver.o build/minisat_System.o build/minisat_Options.o"

nice -n 10 $CXX $FLAGS -Iminisat -Isrc src/rn.cpp src/encoder.cpp src/graph.cpp \
  $MINISAT_OBJS -o rn
nice -n 10 $CXX $FLAGS -Isrc src/cstest.cpp src/graph.cpp -o cstest
nice -n 10 $CXX $FLAGS src/brute.cpp -o brute
echo "built: rn cstest brute"

# Optional second solver: Glucose (official repository, pinned commit), used
# by rn_glucose to re-decide candidates with a different solver.
GLUCOSE_REPO=https://github.com/audemard/glucose.git
GLUCOSE_COMMIT=fbf47723e7f2f03847bef3418e9a3df90dacc34b
if [ "${WITH_GLUCOSE:-1}" = 1 ]; then
  if [ ! -d glucose/.git ]; then
    git clone "$GLUCOSE_REPO" glucose
  fi
  if [ "$(git -C glucose rev-parse HEAD)" != "$GLUCOSE_COMMIT" ]; then
    git -C glucose checkout -q "$GLUCOSE_COMMIT"
  fi
  for f in core/Solver core/lcm utils/System utils/Options; do
    nice -n 10 $CXX $FLAGS -Wno-everything -Iglucose -c "glucose/$f.cc" \
      -o "build/glucose_$(basename $f).o"
  done
  GLUCOSE_OBJS="build/glucose_Solver.o build/glucose_lcm.o build/glucose_System.o build/glucose_Options.o"
  nice -n 10 $CXX $FLAGS -DUSE_GLUCOSE -Wno-logical-op-parentheses -Iglucose -Isrc src/rn.cpp src/encoder.cpp \
    src/graph.cpp $GLUCOSE_OBJS -o rn_glucose
  echo "built: rn_glucose"
fi

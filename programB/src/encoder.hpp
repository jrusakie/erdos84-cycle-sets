// SAT decision procedure: is the length set T realised by a graph on n
// vertices? See README.md for the encoding and the justification of every
// constraint.
#pragma once
#include <cstdint>

#include "graph.hpp"

namespace cs {

struct Options {
  // Constraints that are only valid under the driver's preconditions
  // (T not in R(n-1)); they can be switched off for self-consistency runs.
  bool minimal = true;   // every edge off the main cycle lies on a chosen cycle
  bool cover = true;     // every vertex off the main cycle lies on a chosen cycle
  // Symmetry breaking (lex-leader, one global variable order).
  bool sym_dihedral = true;  // rotations and reflections of the main cycle
  bool sym_ext = true;       // transpositions of vertices off the main cycle
  // Auxiliary-variable symmetry and redundant constraints.
  bool orient = true;  // fixes the orientation of each chosen cycle
  bool card = true;    // explicit "exactly L vertices" counter per chosen cycle
  // Parity lemma (M = max T even, T has an odd length): a witness has a
  // parity-violating excursion of the main cycle or an odd cycle with at most
  // one vertex on it. Used as a filter (no SAT call when neither can exist)
  // and as a clause.
  bool parity = true;
  // Forbidden cycles added before the first solve.
  int eager_len = 4;  // every forbidden cycle of length <= eager_len
  bool ears = true;   // forbidden cycles made of a main-cycle arc and an ear
                      // of length 2 or 3 through vertices off the main cycle
  // Lazy loop.
  int per_round = 64;   // forbidden cycles excluded per round (shortest first)
  bool images = false;  // also exclude the dihedral images of those cycles
};

struct Result {
  bool realizable = false;
  Graph witness;   // model graph (unminimised) when realizable
  int rounds = 0;  // SAT calls (0: ruled out by the parity lemma, no SAT call)
  long excluded = 0;  // forbidden-cycle clauses added lazily
  int vars = 0;
  long clauses = 0;  // clauses of the initial encoding
  uint64_t conflicts = 0;
};

// Decides whether T (bit L <-> length L, all L in 3..n, T non-empty) is the
// cycle set of some graph on n vertices. With opt.cover the answer is only
// guaranteed under the precondition T not in R(n-1).
Result decide(int n, uint32_t T, const Options& opt);

// "minisat" or "glucose" (chosen at compile time).
const char* solver_name();

}  // namespace cs

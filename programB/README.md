# Independent computation of R(n) (OEIS A399654)

> Layout note: in this repository the outputs of `runs/final` (the result) are in
> `../data/R<n>_programB.txt` and `../data/log<n>_programB.tsv`; the validation outputs
> are in `validation/`; the other runs mentioned below are not included. "../code",
> "../scratch" etc. refer to the directory in which this program was written.


R(n) is the family of cycle sets CS(G) = { L >= 3 : G has a simple cycle of
length L } over all simple graphs G with at most n vertices. This directory
contains an implementation written from scratch to cross-check another one.
It shares no code with it, uses different SAT solvers (MiniSat, and Glucose
as a second solver; not CaDiCaL) and a different encoding of the required
cycles (arc and rank variables, no "position i of the cycle is vertex v"
variables). Nothing under `../code`, `../scratch`, `../tools` or
`../sources/gh_manman4_399654` was read.

## Results

|R(n)| for n = 0..16 equals the known values of A399654
(1, 1, 1, 2, 4, 6, 11, 21, 40, 75, 133, 247, 467, 878, 1644, 3152, 5947), and
**|R(17)| = 11273** and **|R(18)| = 21342**. Final configuration (`runs/final`, MiniSat,
all options on), CPU seconds of one core (Apple M5 Pro, `nice -n 10`, other
jobs running on the other cores):

| n | \|R(n)\| | new: by union + by SAT | SAT decisions | unrealisable (by the parity lemma alone) | CPU (s) | slowest candidate |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 2 | 0 + 1 | 1 | 0 (0) | 0.00 | |
| 4 | 4 | 0 + 2 | 2 | 0 (0) | 0.00 | |
| 5 | 6 | 0 + 2 | 4 | 2 (0) | 0.00 | |
| 6 | 11 | 0 + 5 | 10 | 5 (4) | 0.00 | |
| 7 | 21 | 1 + 9 | 20 | 11 (2) | 0.00 | |
| 8 | 40 | 2 + 17 | 41 | 24 (8) | 0.01 | |
| 9 | 75 | 1 + 34 | 87 | 53 (8) | 0.04 | |
| 10 | 133 | 5 + 53 | 176 | 123 (64) | 0.12 | |
| 11 | 247 | 7 + 107 | 372 | 265 (32) | 0.57 | |
| 12 | 467 | 11 + 209 | 766 | 557 (152) | 2.04 | {4,6,7,8} 0.035 s |
| 13 | 878 | 19 + 392 | 1562 | 1170 (128) | 7.95 | {4,5,6,7,8,9,10,11,13} 0.17 s |
| 14 | 1644 | 44 + 722 | 3174 | 2452 (880) | 28.22 | {3,5,7,9,10} 0.37 s |
| 15 | 3152 | 81 + 1427 | 6467 | 5040 (432) | 115.86 | {4,6,7,9,11,12,13} 0.96 s |
| 16 | 5947 | 129 + 2666 | 13103 | 10437 (1984) | 421.06 | {4,6,9,11,12,13} 3.58 s |
| **17** | **11273** | 241 + 5085 | 26580 | 21495 (1504) | 2007.85 | {4,6,7,8,9,10,11,13,15,16,17} 21.4 s |
| **18** | **21342** | 471 + 9598 | 53792 | 44194 (11040) | 7283.11 | {4,6,8,9,10,11,13,15,16,17} 163.7 s |

"SAT decisions" counts the candidates (subsets of {3..n} not in R(n-1) and
not obtained by union); those ruled out by the parity lemma need no SAT call.

**Cost.** The time per level grows by a factor 3.5–4.8 (28 → 116 → 421 →
2008 s). At n = 17 the 16384 candidates with M = 17 (odd, so no parity lemma)
take 1178 s, the 6523 with M = 16 take 312 s and those with M <= 15 the rest
(the cost per candidate grows with the number n - M of outer vertices; the
slowest candidates have odd M). The order-18 run used 7,283 CPU seconds. See the [order-18 note](../ORDER18.md).
Memory stays below 50 MB.

**Same families from different runs** (`compare_runs.py`, every n listed):

| Run | Solver | Parity lemma | n | CPU at the largest n |
| --- | --- | --- | --- | --- |
| `runs/final` | MiniSat | per odd length | 0..17 | see above |
| `runs/main` | MiniSat | earlier, weaker form | 0..16 | n = 16: 664 s (slowest 106 s) |
| `runs/main_glucose` | Glucose | earlier, weaker form | 16 | 605 s (slowest 25 s) |
| `runs/dev` | MiniSat | none | 0..15 | n = 15: 254 s (slowest 33 s) |
| `runs/glucose` | Glucose | none | 0..16 | n = 16: 1624 s (slowest {4,6,8,9,10}, 150 s) |
| `runs/val_*` | MiniSat | see `validate.sh` | 0..13 (0..12) | |

### Validation

* **Cycle routines** (`./cstest`): known graphs (cycles, complete and
  complete bipartite graphs, Petersen {5,6,8,9}, wheels, theta(2,3,3)
  {5,6}) and 4000 random graphs: routines A and B agree, and all 288 819
  cycles reconstructed from the dynamic programme (the ones the lazy loop
  excludes) are simple cycles of the graph on the right vertex set.
* **Exhaustive enumeration** (`./brute 8`, separate code): all labelled
  graphs on k <= 8 vertices with minimum degree >= 2, and R(k) = R(k-1) u
  {their cycle sets} (a vertex of degree <= 1 lies on no cycle, so a graph
  with one has its cycle set in R(k-1)); same families as the SAT runs for
  n <= 8 (`validation/brute_n8.txt`).
* **Graph atlas** (`atlas_check.py`): R(n) for n <= 7 from all graphs of the
  networkx atlas; same families (`validation/atlas.txt`).
* **networkx** (`verify_nx.py`): every witness of `runs/final` for n <= 17
  has exactly its set as cycle set; masks distinct, lengths within 3..n,
  R(n-1) contained in R(n), counts equal to A399654 for n <= 16
  (`validation/verify_nx_final.txt`). The driver had already checked every
  witness with routines A and B.
* **Runs with different solvers and lemmas** give identical families (table
  above): MiniSat and Glucose; no parity lemma, the weaker form and the
  per-length form.
* **Self-consistency** (`validate.sh`, `validation/validate.txt`): each
  optional constraint switched off in turn (n <= 13), and all of them at once
  together with the union closure (n <= 12, only the main cycle, the chord
  rule, the chosen cycles and the lazy loop remain): identical families in
  all 12 runs.
* **Parity lemma**: the filter agrees with the lemma-free decisions of
  `runs/dev` for n <= 15 (`validation/parity_filter_check.txt`), and n = 16
  was recomputed without the lemma (`runs/glucose`: same family). For n = 17,
  a lemma-free re-decision of the 1504 candidates that the lemma ruled out
  without SAT (`validation/parity_nolemma_check.sh runs/final 17 rn_glucose`)
  was started and then stopped on request before it finished, because the
  other implementation, which does not use the parity lemma, decides every
  n = 17 candidate itself. It produced no result.

### What is not certified

* Unsatisfiability is not certified by proof logs (no DRAT/LRAT checking):
  every "not realisable" relies on MiniSat or Glucose and on the encoding.
  Mitigation: two solvers, several encodings with different constraints,
  exhaustive enumeration for n <= 8, agreement with A399654 for n <= 16.
* The mathematical arguments (the Manyama lemma, the labelling argument
  behind the symmetry breaking, the parity lemma) are proved in this README;
  nobody else has checked these proofs. The parity lemma is avoided entirely
  by `runs/dev` (n <= 15) and `runs/glucose` (n <= 16); the consequences of the Manyama
  lemma (minimality and cover) are used by every run except the
  `nominimal`, `nocover` and `plain` validation runs (n <= 13 or 12).
* R(17) comes from one full run (MiniSat). Its witnesses were checked by
  three routines. Of its 21495 unrealisable candidates, the 19991 decided by
  SAT were decided by MiniSat only, and the 1504 ruled out by the parity lemma
  alone were not re-decided here: the lemma-free re-check was started and
  stopped on request, because the other implementation, which does not use
  the lemma, decides those candidates itself. A second full run,
  `rn_glucose --from 17` on a copy of `runs/final` (about 35 minutes), or a
  lemma-free one (`--no-parity`, about 1.5–2 hours estimated from the n = 16
  runs: without the lemma the candidates with even M cost 2.5–46 times more,
  those with odd M about the same), would add a second solver; the
  comparison with the other implementation is the main test.

## Contents

| Path | What it is |
| --- | --- |
| `build.sh` | Clones MiniSat and Glucose (official repositories, pinned commits), patches MiniSat, builds `rn`, `rn_glucose`, `cstest`, `brute` |
| `minisat-compat.patch` | Syntax-only patch so that MiniSat 2.2 compiles with current clang (default argument in a friend declaration, `"%"PRIi64` literals, `memUsedPeak` signature on macOS) |
| `src/graph.{hpp,cpp}` | Graphs as bitmasks; the two cycle-set routines; cycle reconstruction |
| `src/encoder.{hpp,cpp}` | SAT encoding and lazy loop, `decide(n, T)`; compiled against MiniSat (`rn`) or Glucose (`rn_glucose`) |
| `src/rn.cpp` | Driver: level by level, union closure, SAT, witness minimisation and checks, files, `--resume` |
| `src/cstest.cpp` | Self-test of the cycle routines |
| `src/brute.cpp` | Exhaustive enumeration of all labelled graphs for n <= 8 (shares no code with the rest) |
| `verify_nx.py` | Re-checks every witness of `R<n>.txt` with networkx (third, independent routine) |
| `atlas_check.py` | R(n) for n <= 7 from the networkx graph atlas |
| `compare_runs.py` | Compares the families of two runs |
| `validate.sh` | Self-consistency runs (each optional constraint off, and all of them off) |
| `validation/` | Outputs of the validation steps and benchmarks |
| `runs/final/` | **Final configuration, MiniSat**: `R0..R17.txt`, `log<n>.tsv`, `summary.tsv` (the result) |
| `runs/dev` | No parity lemma, MiniSat, n <= 15 |
| `runs/glucose` | No parity lemma, Glucose, n <= 16 (n = 16 run separately with `--from 16 --no-parity`) |
| `runs/main`, `runs/main_glucose` | Earlier, weaker form of the parity lemma: MiniSat n <= 16, Glucose n = 16 |
| `runs/g14`, `runs/g14nodih` | Glucose, n <= 14, with and without dihedral symmetry breaking (benchmark) |
| `runs/val_*` | Self-consistency runs of `validate.sh` |
| `validation/parity_nolemma_check.sh` | Re-decides without the lemma the candidates that the parity lemma ruled out |

## Output format

* `R<n>.txt`: one line per set of R(n), sorted by mask: the set as a decimal
  bitmask (bit L set iff length L is in the set), then a witness as
  space-separated edges `u-v` on vertices `0..n-1`. The empty set is the line
  `0`. Every witness is edge-minimal for its set and was checked by both
  cycle routines of `src/graph.cpp` before being written.
* `log<n>.tsv`: one line per subset of {3..n} not in R(n-1): `n, mask, set,
  decision, rounds, excluded, conflicts, vars, clauses, cpu_s, witness`.
  `decision` is `UNION` (obtained by gluing two smaller witnesses, no SAT
  call), `SAT` (realisable, witness found by the solver) or `UNSAT` (proved not
  realisable on n vertices). `rounds` is the number of SAT calls of the lazy
  loop (0: ruled out by the parity lemma without any SAT call), `excluded` the
  number of forbidden-cycle clauses added lazily, `cpu_s` the CPU seconds of
  the whole decision (encoding, solving, witness minimisation and checks).
* `summary.tsv`: one line per level: |R(n)|, new sets, how many by union and
  by SAT, number of SAT decisions, CPU time, slowest candidate. The first line
  records the options and the solver.

## Mathematics

### Reduction to one decision per candidate

R(n-1) is contained in R(n) (add an isolated vertex), so at order n only the
subsets T of {3..n} with T not in R(n-1) need a decision. For them:

1. **Union closure.** If T1 is in R(n1) and T2 in R(n2) with n1 + n2 = n + 1,
   then T1 u T2 is in R(n): identify one vertex of a witness of T1 with one
   vertex of a witness of T2. Every cycle of the glued graph lies in one of the
   two parts (the glued vertex separates them), so its cycle set is T1 u T2.
   These sets are accepted without SAT (`UNION` in the log); their witnesses
   are still minimised and checked by both routines.
2. **SAT** on every remaining candidate (`decide(n, T)`).

### Lemma (Manyama) and its proof

Let W be a graph with CS(W) = T that is edge-minimal (no edge can be deleted
without changing the cycle set). Then for every edge e of W there is a length
L(e) in T such that e lies on every L(e)-cycle of W. Consequently, if one cycle
C_L of each length L in T is chosen in any way, W is the union of the chosen
cycles, and |E(W)| <= sum of T.

*Proof.* Deleting an edge cannot create a cycle, so CS(W - e) is contained in
CS(W) = T, and by minimality it is a proper subset. Some L in T has no cycle in
W - e, i.e. every L-cycle of W contains e. Whatever cycles are chosen, the
chosen C_L contains e. So every edge lies on a chosen cycle. ∎

### The formula for a candidate T (n vertices, M = max T, T' = T \ {M})

Let W be a witness on the vertex set {0..n-1}, made edge-minimal by deleting
edges. A labelling of W is *valid* if 0, 1, ..., M-1 (in this order) is a cycle
of W; valid labellings exist because W has an M-cycle. The group H = D_M x
Sym({M..n-1}) (rotations and reflections of the cycle 0..M-1, and permutations
of the other vertices) maps valid labellings to valid labellings. Fix one total
order of the edge variables (row-major: (0,1), (0,2), ..., (0,n-1), (1,2), ...)
and let X* be the lexicographically largest edge vector among all valid
labellings of W. Every constraint below is satisfied by X* together with an
arbitrary choice of one cycle of each length of T' (encoded as described), so
if the formula is unsatisfiable, T is not realisable on n vertices. In what
follows, the *main cycle* is 0, 1, ..., M-1 and the vertices M..n-1 are the
*outer* vertices.

* `x_uv` for every pair: the graph. *Main cycle*: `x_{i,i+1}` and `x_{0,M-1}`
  are true (valid labelling). *Chords*: a chord {i, j} of the main cycle with
  j - i = d closes cycles of lengths d + 1 and M - d + 1 with the two arcs; it
  is fixed to false unless both lengths are in T.
* **One cycle C_L for each L in T'** (no position variables):
  * `in^L_v` (v on C_L) and arc variables `a^L_uv` for ordered pairs (C_L
    oriented), with `a^L_uv -> x_uv`, `a^L_uv -> in^L_u, in^L_v`; every vertex
    with `in^L_v` has exactly one outgoing and exactly one incoming arc (at
    least one by a clause, at most one pairwise); no 2-cycles.
  * `root^L_v` is defined as `in^L_v` and no smaller vertex on C_L (a prefix
    chain); some vertex is on C_L; the root is at most n - L.
  * Ranks in order encoding, `r^L_{v,k}` = "the distance from the root to v
    along the oriented cycle is at least k", k = 1..L-1. Vertices off C_L and
    the root have rank 0; along an arc u -> v whose head is not the root,
    rank(v) = rank(u) + 1 <= L - 1; the tail of the arc entering the root has
    rank L - 1. This is a Miller-Tucker-Zemlin style subtour elimination: a
    cycle of arcs avoiding the root would need strictly increasing ranks all
    the way round, and the cycle through the root has exactly L vertices.
    Hence every model contains an L-cycle of the graph (the driver also checks
    this on every model). Conversely, for any L-cycle of the graph, orienting
    it, taking its minimum vertex as root and its distances as ranks
    satisfies every clause.
  * *Orientation* (`--no-orient` disables): the successor of the root is
    smaller than its predecessor. Every cycle has exactly one such
    orientation.
  * *Counter* (`--no-card` disables): a sequential counter stating that exactly
    L vertices have `in^L_v`. Implied by the ranks; added only for propagation
    (it matters a lot, see the notes below).
* **Minimality** (`--no-minimal` disables): every edge variable that is not
  constant implies that some chosen C_L (L in T') uses that edge in one of its
  two directions. Valid by the lemma applied to the choice {main cycle} u
  {C_L : L in T'}: every edge of W lies on a chosen cycle, and an edge that is
  not a main-cycle edge does not lie on the main cycle.
* **Cover** (`--no-cover` disables): every outer vertex lies on some chosen
  C_L. Since T is not in R(n-1), W has no isolated vertex (deleting it would
  give a witness on n - 1 vertices); an edge at an outer vertex is not a
  main-cycle edge, so it lies on a chosen C_L with L in T', and so does the
  vertex. This is the only constraint that uses the precondition T not in
  R(n-1); the single-candidate mode `rn --n N --set ...` therefore answers
  under that assumption (use `--no-cover` for an unconditional answer).
* **Parity lemma** (`--no-parity` disables), see below: when M is even, for
  every odd l in T, a clause "(a) or (b)" on the chosen C_l, and no SAT call at
  all when for some odd l neither is possible.
* **Symmetry breaking** (lex-leader): for every non-identity element h of the
  dihedral group of the main cycle (`--no-dihedral` disables) and every
  transposition of two outer vertices (`--no-ext` disables): X >=_lex X o h,
  i.e. position (u, v) of the row-major order compares `x_uv` with
  `x_{h(u)h(v)}`. Encoded with prefix-equality variables `e_{i+1} <-> e_i and
  (A_i <-> B_i)` and clauses `e_i -> (A_i or not B_i)`. X* satisfies all of
  them because it is the maximum over all valid labellings, hence over its
  H-orbit. All constraints use the same variable order, which is what makes
  them jointly sound.
* **Eager forbidden cycles** (`--eager K`, default 4): for every length l <= K
  not in T, the clause "not all edges of this cycle" for every l-cycle of K_n.
  **Ears** (`--no-ears` disables): for main-cycle vertices i < j at distance
  d = j - i and outer vertices v, w, the paths i-v-j and i-v-w-j close cycles
  of lengths d + 2, M - d + 2 (resp. d + 3, M - d + 3) with the two arcs of
  the main cycle; if one of these lengths is not in T the path is forbidden.
  Each of these clauses forbids one specific cycle whose length is not in T,
  so W satisfies it.
* **Lazy loop.** Solve; read the graph G of the model; compute all cycles of G
  by the subset dynamic programme. If G has no cycle with a length outside T,
  G is a witness (the driver then minimises it and checks it with both
  routines). Otherwise add the clause "not all edges of this cycle" for up to
  `--per-round` (default 64) cycles of forbidden lengths found in G, one per
  vertex subset, shortest first, and solve again. Each such clause is
  satisfied by every witness. Every round excludes at least one cycle present
  in the current model, so the loop terminates; UNSAT proves that T is not
  realisable on n vertices.

Options that are switched off give a weaker formula with the same answers,
which is how the self-consistency runs were made.

### Parity lemma

*Lemma.* Let W be a graph with CS(W) = T, M = max T even, and C an M-cycle of
W. Call *excursion* of C a path Q of W between two distinct vertices x, y of C
whose internal vertices are not on C and which is not an edge of C (a chord is
an excursion with |Q| = 1). Then every odd cycle Z of W satisfies

* (a) some segment of Z is an excursion Q such that |Q| + d and |Q| + M - d
  are odd and in T, where d and M - d are the lengths of the two arcs of C
  between the ends of Q; or
* (b) Z has at most one vertex on C.

*Proof.* For an excursion Q, Q plus either arc is a cycle of W, so |Q| + d and
|Q| + M - d are in T; they have the same parity because M is even. Colour the
vertices of C = 0, 1, ..., M-1 by the parity of their index; as M is even,
every edge of C joins different colours. Let Z be an odd cycle with at least
two vertices on C. The vertices of C met by Z cut Z into segments whose
internal vertices are off C; each segment is an edge of C or an excursion. An
edge of C, and an excursion with |Q| ≡ d (mod 2), have a length congruent
modulo 2 to the colour difference of their ends. If all segments were like
that, |Z| would be congruent to the sum of the colour differences around a
closed walk, which is even. So some segment is an excursion with |Q| + d odd:
case (a). If Z has at most one vertex on C, case (b). ∎

*Use.* C is the main cycle and n - M vertices are off it. For an l-cycle Z
(l odd): in case (a) the excursion has |Q| - 1 <= n - M internal vertices and
|Q| <= l - 1 (Z has other edges); in case (b), Z has at least l - 1 vertices
off C, so l - 1 <= n - M. If for some odd l in T neither is possible, T is
not realisable on n vertices and no SAT call is made (`UNSAT`, `rounds = 0`).
Otherwise, for every odd l in T the lemma is applied to the chosen C_l (an
arbitrary l-cycle): a clause "(a) or (b)" with one auxiliary variable per
possible excursion (a chord, or an ordered sequence of distinct outer
vertices between main-cycle vertices i < j) implying that C_l uses each of its
edges (arc variables in either direction), and, if l - 1 <= n - M, one
variable implying that C_l has at most one vertex in 0..M-1. If these
clauses would need more than 100000 excursion variables in total (over all
odd l), they are all omitted (a partial disjunction would not be valid); the
filter still applies.

The lemma removes the hardest part of the search, a parity argument the
solver could only make case by case. For example, for {4,6,8,10,11,12} at
n = 15 no excursion of the main 12-cycle through at most 3 outer vertices
changes the parity (it would need |Q| = 5), and an 11-cycle cannot have 10
vertices off the main cycle, so no 11-cycle can exist; without the lemma
MiniSat needed 404 704 conflicts (12.6 s, `runs/dev/log15.tsv`) to refute it.
{3,4,6,8,10,11,12} at n = 16 went from 106 s (earlier, weaker form of the
lemma, `runs/main`) to 2.2 s.

The filter was checked against the decisions of the runs made without it
(`validation/parity_filter_check.txt`): at n = 5..15, every candidate it rules
out was found unrealisable by SAT without any parity reasoning (`runs/dev`).
At n = 16 the comparison run (`runs/main`) already used the weaker form of
the lemma, which ruled out 1856 of the 1984 candidates by itself; the
lemma-free check of n = 16 is the Glucose run described under Results.

### What matters for speed

Measured on single candidates (`validation/opt_bench_n15.txt`,
`validation/solver_bench_n15.txt`, `validation/parity_tail_n16.txt`) and on
whole levels (`runs/*/summary.tsv`); CPU seconds of one core.

* **Counter** (`--no-card`): essential. Without it the hardest set at n = 15,
  {4,6,8,10,11,12}, did not finish in 90 s (11 s with it; Glucose, before the
  parity lemma), and {4,6,8,9,10,12} took 12.1 s instead of 6.0 s.
* **Dihedral symmetry breaking**: halves the time of a level (n = 14,
  Glucose, before the parity lemma: 133 s without it, 66 s with it;
  `runs/g14nodih`, `runs/g14`).
* **Orientation** of the chosen cycles: 1.2–1.45x on the hard sets
  (16.0 s / 7.3 s without, 11.0 s / 6.0 s with).
* **Transpositions of outer vertices and ears**: 5x fewer lazy rounds
  (e.g. 142 and 132 rounds without them, 27 with them) but little change in
  time. **Minimality and cover**: neutral on single sets (switching minimality
  off was even slightly faster on one of them); they are kept because they
  are cheap and sound. `--eager 5` was slower than the default `--eager 4`.
* **Parity lemma**: the levels became 2.2x (n = 15: 254 s → 116 s) and 1.6x
  (n = 16: 664 s with the earlier, weaker form of the lemma → 421 s) faster
  (n = 16 without any lemma: 1624 s with Glucose, slowest candidate 150 s),
  and the slowest candidate of n = 16 went from 106 s to 3.6 s. The hardest
  candidates left have an odd maximum M, where there is no such lemma (every
  excursion of an odd cycle creates one even and one odd cycle), e.g.
  {4,6,9,11,12,13} at n = 16 (3.6 s).
* **MiniSat vs Glucose**: Glucose is much better on hard unsatisfiable
  candidates (at n = 16 with the weaker lemma, 22 s instead of 106 s on the
  slowest one), MiniSat slightly better on the bulk (n = 15 without the lemma:
  254 s vs 268 s). With the per-length parity clause the hard tail is gone and
  both solvers take about the same time.
* **`--images`** (also exclude the dihedral images of each excluded cycle,
  off by default) made the n <= 13 self-consistency run 1.4x faster than the
  default (5.6 s instead of 8.0 s at n = 13); it was not tried at larger n
  and may be worth trying for n = 18.
* **Memory**: 20–50 MB resident for `rn` at n <= 17.

## Checking witnesses

* Routine A (`cycle_lengths_dp`): dynamic programme over vertex subsets. For
  a subset S with minimum s, `dp[S]` is the set of v such that some path from s
  to v has vertex set exactly S; S carries a cycle iff |S| >= 3 and some v in
  `dp[S]` is adjacent to s.
* Routine B (`cycle_lengths_dfs`): depth-first enumeration of all simple
  cycles from their minimum vertex, written separately (adjacency lists,
  explicit stack).
* Every witness written by `rn` is first made edge-minimal (greedy deletion;
  one pass suffices because an edge that cannot be deleted never becomes
  deletable) and then must give exactly T under both routines, otherwise the
  program stops. Every model of the lazy loop must also contain all lengths of
  T (a failed check would reveal an encoding bug and stops the program).
* `verify_nx.py` recomputes every witness of every file with
  `networkx.simple_cycles`.

## Commands

Everything runs single-threaded; launch long runs under `nice -n 10`. The
Python scripts use the existing virtualenv (`../.venv`, networkx 3.7) with
`-I`.

```bash
cd programB
./build.sh          # clone/patch/build MiniSat and Glucose; rn, rn_glucose, cstest, brute
./cstest            # self-test of the two cycle routines

# R(0..16) from scratch (about 10 minutes), then R(17) reusing R0..R16.txt
# (about 34 minutes)
nice -n 10 ./rn --to 16 --dir runs/final --progress 2000
nice -n 10 ./rn --from 17 --to 17 --dir runs/final --progress 2000
# after an interruption, the same command with --resume reuses the decisions
# already in log<n>.tsv (logged witnesses are re-verified)
nice -n 10 ./rn --from 17 --to 17 --dir runs/final --progress 2000 --resume

# without the parity lemma, with Glucose (runs/glucose: n <= 15 with --to 15,
# then n = 16 with --from 16, about 30 minutes)
nice -n 10 ./rn_glucose --to 15 --dir runs/glucose --no-parity
nice -n 10 ./rn_glucose --from 16 --to 16 --dir runs/glucose --no-parity --progress 2000

# not run: R(17) with Glucose (about 35 minutes), on a copy of R0..R16.txt
mkdir -p runs/final_glucose && cp runs/final/R{0..16}.txt runs/final_glucose/
nice -n 10 ./rn_glucose --from 17 --to 17 --dir runs/final_glucose --progress 2000

# a single candidate (assumes T not in R(n-1); add --no-cover otherwise)
./rn --n 16 --set 3,4,6,8,10,11,12

# validation
nice -n 10 ./brute 8 runs/final                              # exhaustive for n <= 8 (~7 min)
../.venv/bin/python -I atlas_check.py runs/final             # n <= 7 from the graph atlas
../.venv/bin/python -I verify_nx.py runs/final 0 17          # every witness, with networkx
../.venv/bin/python -I compare_runs.py runs/final runs/glucose 0 16
./validate.sh runs/final                                     # self-consistency runs (~4 min)
../.venv/bin/python -I validation/parity_filter_check.py runs/dev 5 15
validation/parity_nolemma_check.sh runs/final 17 rn_glucose  # lemma-free re-check (n = 17: stopped on request, not completed)
```

Options of `rn` (all on by default): `--no-union`, `--no-minimal`,
`--no-cover`, `--no-dihedral`, `--no-ext`, `--no-orient`, `--no-card`,
`--no-parity`, `--no-ears`, `--eager K` (0 disables), `--per-round K`,
`--images` (off by default: also exclude the dihedral images of each excluded
cycle). `--progress K` prints a line every K SAT decisions. `rn_glucose` is the
same program compiled against Glucose; it prints a few `c ...` lines of its
own on standard output (Glucose's adaptive strategy messages).

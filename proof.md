# Erdős problem 84 · The reduction and the computation through order 17

The [order-18 extension](ORDER18.md) uses the same reduction. The original results and review below cover orders through 17.

Status labels: **[proved]** = proved here in full; **[cited]** = taken from the literature;
**[computational]** = established by the programs in `code/` (and the independent program in
`programB/`), with the data in `data/`.

## 0. Definitions and result

For a finite simple graph G, its *cycle set* is CS(G) = { L ≥ 3 : G has a cycle of length L }.
Let R(n) be the family of the sets CS(G) over all graphs G with at most n vertices, and
f(n) = |R(n)|. This is the f(n) of Erdős problem #84 (graphs on n vertices; isolated vertices
change nothing, Lemma 1) and the sequence OEIS A399654.

**Theorem [computational].** f(13) = 878, f(14) = 1644, f(15) = 3152, f(16) = 5947 and
f(17) = **11273**.

- f(n) for n ≤ 12 is in OEIS A399654 (Manyama, Sept 2026; for n ≤ 10 also Dunås, Uppsala
  report 2026:24), and f(13..16) there is due to Boutarin (Nov 2026) **[cited]**. To our
  knowledge f(13..16) had a single source until now; the computation here confirms them with
  two further independent programs and gives the complete families R(13..16), which agree
  set by set with Boutarin's published witness list.
- The order-17 computation extends the published table through 16.

## 1. Facts used

**Lemma 1 (padding) [proved].** R(n) is also the family of cycle sets of graphs with exactly n
vertices, and R(n−1) ⊆ R(n). *Proof.* Adding isolated vertices changes no cycle. □

**Lemma 2 (edge-minimal witnesses) [proved].** Let T ≠ ∅, and let W be a graph with
CS(W) = T that is edge-minimal with this property. For every edge e of W there is a length
L(e) ∈ T such that every cycle of W of length L(e) contains e. Consequently, if one cycle
C_L ⊆ W of each length L ∈ T is chosen, then E(W) = ∪_{L∈T} E(C_L).

*Proof.* Deleting e destroys cycles and creates none, so CS(W − e) ⊆ T, and by minimality
CS(W − e) ≠ T. Hence some L ∈ T has no cycle in W − e: every L-cycle of W contains e. Put
L(e) = L. The chosen C_{L(e)} is an L(e)-cycle of W, so it contains e. □

(This is the edge lemma used in Manyama's programs for A399654 **[cited]**; he has also
formalized it in Lean 4, theorem `eq_biUnion_selected_cycles_and_partial_subset` in
`A399654Lean/EdgeCover.lean`, github.com/manman4/OEIS_03, folder 399/399654, 19 Dec 2026.)

**Lemma 3 (normal form) [proved].** Let T ∈ R(n), T ≠ ∅, M = max T. There are a graph W on the
vertex set {0, …, n−1} with CS(W) = T and cycles C_L ⊆ W (L ∈ T) such that

- (a) C_M is the cycle 0, 1, …, M−1, 0;
- (b) E(W) = ∪_{L∈T} E(C_L);
- (c) let x(W) be the 0/1 vector of the pairs {u < v}, listed in row-major order
  (0,1), (0,2), …, (0,n−1), (1,2), …; then x(W) ≥_lex x(γW) for every γ in the group
  Γ = D_M × Sym({M, …, n−1}), where D_M (rotations and reflections) acts on {0, …, M−1} as the
  symmetry group of the cycle of (a) and fixes M, …, n−1, while the second factor permutes
  M, …, n−1 and fixes 0, …, M−1;
- (d) each C_L with L < M is written as a cyclic sequence (c_0, …, c_{L−1}) of distinct
  vertices with c_0 = min C_L and c_1 < c_{L−1}.

*Proof.* Take a witness on at most n vertices, delete edges while the cycle set stays T, and
pad with isolated vertices (Lemma 1): this gives an edge-minimal W_0 on n vertices. Choose its
cycles C_L and relabel so that C_M is 0, …, M−1, 0; by Lemma 2, (a) and (b) hold. Every γ ∈ Γ
maps the edge set of the cycle 0, …, M−1, 0 onto itself, and γW_0 is again an edge-minimal
witness; with the images of the chosen cycles, (a) and (b) hold for it. Let W be the
lexicographically largest x(γW_0), γ ∈ Γ; then (c) holds, because Γ is a group. Finally (d) is
only a choice of starting point and direction for writing each cycle. □

**Corollary 4 [proved].** The W of Lemma 3 also satisfies:

1. x(W) ≥_lex x(σW) for every σ ∈ D_M;
2. for M ≤ j < n − 1: the rows (x_{k,j})_{0≤k<M} and (x_{k,j+1})_{0≤k<M} satisfy
   row_j ≥_lex row_{j+1}, and if vertex j+1 is not isolated then neither is j.

*Proof.* (1) is (c) for γ = σ. For (2) let τ be the transposition (j j+1). The coordinates
where x(W) and x(τW) can differ are, in row-major order, the pairs (0,j), (0,j+1), (1,j),
(1,j+1), …, (j−1,j), (j−1,j+1), then (j,k) for k > j+1, then (j+1,k) for k > j+1; the value of
x(τW) at (k,j) is x_{k,j+1} and conversely. So x(W) ≥_lex x(τW) says: at the first k < j with
x_{k,j} ≠ x_{k,j+1} we have x_{k,j} = 1, and if there is no such k, then at the first
k > j+1 with x_{j,k} ≠ x_{j+1,k} we have x_{j,k} = 1. Restricting the first comparison to
k < M (a prefix, since j ≥ M) gives row_j ≥_lex row_{j+1}. If j were isolated and j+1 not,
then j+1 has a neighbour k ≠ j (the edge {j, j+1} would make j non-isolated); every
coordinate of vertex j is 0, so the first difference has x_{·,j} = 0 < 1, a contradiction. □

## 2. The decision procedure (program `code/cyclesat.cpp`)

The general scheme (longest cycle fixed as 0, …, M−1, position variables for the other
cycles, cycles of forbidden lengths excluded lazily in an incremental SAT solver) is that of
Manyama's program `399654_03.c` for n ≤ 12 **[cited]**. New here are the coverage constraint
(E5) from Lemma 2, which replaces his bound of ΣT on the number of edges, the symmetry
breaking (E6), and an exhaustive search for forbidden cycles that scales to n = 17.

Input: n and a set T ⊆ {3, …, n} with M = max T. If T = {M} the answer is "realizable" (the
cycle C_M). Otherwise the program builds a CNF formula:

- edge variables x_{uv}, u < v < n; position variables y_{L,i,v} ("vertex v is at position i
  of C_L") for L ∈ T, L < M, 0 ≤ i < L; and t_{L,i,u,v} ("C_L goes from u at position i to v at
  position i+1 mod L");
- (E1) x_{i,i+1 mod M} = 1 for 0 ≤ i < M;
- (E2) every position holds exactly one vertex, and no vertex holds two positions of the same
  C_L;
- (E3) t_{L,i,u,v} ↔ (y_{L,i,u} ∧ y_{L,i+1,v}), and t_{L,i,u,v} → x_{uv};
- (E4) the normalisation (d): y_{L,0,v} → ¬y_{L,i,u} for u < v and i ≥ 1, and
  ¬(y_{L,1,v} ∧ y_{L,L−1,u}) for u < v;
- (E5) every non-base edge lies on a chosen cycle: x_{uv} → ∨_{L,i} (t_{L,i,u,v} ∨ t_{L,i,v,u});
- (E6) Corollary 4: the lexicographic constraints for all 2M − 1 non-trivial σ ∈ D_M, and the
  row order and "used prefix" rules for the vertices M, …, n−1. They use auxiliary variables:
  for each comparison A ≥_lex B, variables e_i ("A and B agree before position i") with the
  clauses e_i → (A_i ∨ ¬B_i) and e_i ∧ (A_i ↔ B_i) → e_{i+1} (for the row order also the
  converse), and for each j ≥ M a variable used_j ↔ ∨_k x_{jk} with used_{j+1} → used_j;
- (E7) if 3 ∉ T, no triangle of K_n; if 4 ∉ T, no 4-cycle of K_n.

Then it repeats: solve (CaDiCaL 3.1.1); if the formula is unsatisfiable, answer "not
realizable"; otherwise read the graph G of the model and search it exhaustively for cycles
whose length is not in T (depth-first enumeration of simple paths, with a fallback to a
dynamic programme over vertex subsets); if there is none, answer "realizable" with witness G;
otherwise add, for each forbidden cycle found (at most 1024 per round; the bound is only a
tuning parameter and plays no role in the proof), the clause "not all edges of this cycle",
and solve again.

**Theorem 5 [proved].** For every T the procedure terminates, and it answers "realizable"
if and only if T ∈ R(n).

*Proof.* Termination: each added clause is violated by the current model, so the models are
pairwise different among the finitely many graphs on n vertices.

If the answer is "realizable", the witness G contains the cycle of (E1) and, by (E2) and (E3),
a cycle of every length L ∈ T with L < M; the final search found no cycle of any other
length; so CS(G) = T and T ∈ R(n).

Conversely let T ∈ R(n), and let W and its cycles be as in Lemma 3. Setting x = x(W) and the
y and t variables from the written cycles satisfies (E1) to (E4); (E5) holds by (b); (E6) by
Corollary 4, with every auxiliary variable set to its intended meaning (e_i true exactly when
the two vectors agree before position i; used_j true exactly when j has a neighbour); (E7)
because W has no cycle of length outside T. Every added clause excludes a
cycle whose length is not in T, which W does not contain, so W satisfies every clause ever
added. The formula is therefore never unsatisfiable, and by termination the procedure answers
"realizable". □

Every witness is re-checked inside the program by the exact subset dynamic programme (and by
the depth-first enumeration when that finishes within its step budget; otherwise this second
internal check is skipped), and again afterwards by `code/verify_witnesses.py` with
`networkx.simple_cycles` and an independent depth-first enumeration **[computational]**.

**The driver.** For n = N_MIN, …, N_MAX the program decides every subset of {3, …, n} that is
not in R(n−1) and sets R(n) = R(n−1) ∪ {the candidates answered "realizable"}; this is correct
by Lemma 1. R(N_MIN − 1) is read from a file, and every witness in it is re-checked (exact
spectrum, vertices in range, no duplicate sets). Each decision is appended at once, with a
checksum, to a checkpoint file whose first line identifies the run (n, switches and a
fingerprint of the candidate list); an interrupted run resumes from it only on request
(RESUME=1) and only if the first line matches, and witnesses read back are re-checked. A lock
prevents two runs from writing the same checkpoint. The tuning switches (cuts per round,
omitting the dihedral constraints, eager 5-cycles) do not affect the argument above.

**Remark (what the computed value f(N) depends on).** Let F be the family written for the
last order N. Every subset of {3, …, N} that is not in F was a candidate at order N (the
candidates are all subsets not in the family read for order N − 1, and F contains that
family) and was answered "not realizable" at order N. Hence F = R(N) as soon as (i) every
witness in F is correct (checked by `code/verify_witnesses.py` on the final file) and (ii)
every "not realizable" answer at order N is correct. Earlier orders matter only through (i).
The second program (`programB/`), with a different encoding and a different SAT solver, checks
(ii) independently.

## 3. Computation and verification

For each n, the candidates are the sets T ⊆ {3, …, n}, T ≠ ∅, not in R(n−1). CPU seconds of one
core (Apple M5 Pro); program A with 1024 cuts per round for n = 17 and 64 for n ≤ 16.

| n | candidates | new realizable | not realizable | CPU A (s) | CPU B (s) | A and B |
|---|-----------|----------------|----------------|-----------|-----------|---------|
| 13 | 1581 | 411 | 1170 | 91 | 8 | identical |
| 14 | 3218 | 766 | 2452 | 247 | 28 | identical |
| 15 | 6548 | 1508 | 5040 | 1088 | 116 | identical |
| 16 | 13232 | 2795 | 10437 | 4692 | 421 | identical |
| 17 | 26821 | 5326 | 21495 | 17440 | 2008 | identical |

- "A and B identical" means that the two families R(n) are equal set by set
  (`code/compare_families.py`); both programs decided every candidate of every order.
- **Witnesses.** For every n ≤ 17, every witness graph written by either program has been
  checked by `code/verify_witnesses.py` (networkx and an independent enumeration), besides
  the internal checks of both programs. This certifies f(17) ≥ 11273 independently of any
  SAT solver.
- **Cross-check with the literature.** For n = 13..16 the families agree set by set with the
  witness list of Boutarin in OEIS A399654 (its sets with at most n witness vertices).
- **Program B** (`programB/`) was written by a separate agent that did not see program A. It uses
  MiniSat, arc and rank variables instead of position variables, gluing of smaller witnesses
  at a vertex, a parity lemma, a cover constraint and eager exclusion of short cycles; its
  mathematics is proved in `programB/README.md`. Its "not realizable" answers for n = 17 were
  all confirmed by program A, which uses none of these extra constraints.
- **Independent review.** Program A and this text were reviewed adversarially by a separate
  agent (`reviews/review_programA.md`, response in `reviews/response_programA.md`).
- Data, logs and SHA-256 checksums: `data/`; commands: `README.md`.

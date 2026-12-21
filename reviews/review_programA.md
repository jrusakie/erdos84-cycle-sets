# Hostile review of Program A (`code/cyclesat.cpp`)

Reviewer: review sub-agent (Claude Opus 5.5), 2026-12-21.

## 0. Scope and versions

- **Read:** `proof.md` (§0–2), `code/cyclesat.cpp`, `code/verify_witnesses.py`,
  `code/compare_families.py`, plus the git history and diffs of these four files and the two
  committed binaries (for provenance only). **Not read:** RESEARCH.md, SUBMISSION.md, CHECKS.md,
  README.md, `scratch/`, `programB/`, `data/`, the CaDiCaL sources.
- **Versions.** The review started on commit 1a97d1e (`cyclesat.cpp` SHA-256 `26142505…`).
  During the review, f91082d changed the program (thread-local DFS step counter,
  checkpoint/resume, default MAXCUT 64 → 1024) and 66b6845 updated proof.md to match. The final
  state reviewed is **HEAD 66b6845**: `cyclesat.cpp` `1023b76f…`, `proof.md` `89fa8ae7…`,
  `verify_witnesses.py` `6fe8357c…`, `compare_families.py` `edd74316…`. Line numbers below refer
  to HEAD. The key tests were run on both versions.
- **Experiments:** binaries and outputs in my own scratch directory; single-threaded;
  `nice -n 10`; n ≤ 12; every run under one minute. Nothing in the repository was modified
  except this report.

## Verdict

**No error found that could make the computed values of f(n) wrong**, provided the program is
used as intended:

- THREADS ≥ 1;
- any `ckpt<n>.txt` already present in OUTDIR was written by the same binary, in the same run
  series;
- `verify_witnesses.py` is run on the final `R<N>.txt`.

Every clause family is sound. All the symmetry-breaking constraints hold at once for one
labelled witness, in the variable order the code really uses. The lazy loop cannot accept a
wrong witness and cannot reach UNSAT through an unsound cut. The forbidden-cycle search is
exhaustive. The program reproduces f(3..12) = 2, 4, 6, 11, 21, 40, 75, 133, 247, 467, and its
families agree set by set with my independent brute force for n ≤ 8.

What remains:

- three residual risks that code reading cannot remove (§9);
- eight problems of robustness and documentation, ranked in §8, none of which changes the
  values under correct use.

The two most relevant problems are both **silent undercounts that `verify_witnesses.py` cannot
detect**, because that script checks soundness only:

- **P1:** THREADS ≤ 0, or a non-numeric THREADS such as `-j8`, means no worker thread runs and
  every candidate is recorded as "not realizable".
- **P2:** a "not realizable" line in `ckpt<n>.txt` is trusted without any check, and the file
  carries no record of which binary or which run wrote it.

A useful structural fact for the submission (§5): the correctness of f(N) at the final order N
depends only on two things.

1. `verify_witnesses.py R<N>.txt N` passes. This covers every set inherited from earlier
   orders.
2. The "not realizable" answers of the order-N run are right, whether computed or read back
   from `ckpt<N>.txt`.

Earlier runs matter only through (1).

## 1. Soundness of the CNF, clause family by clause family

Let W and its cycles C_L be as in Lemma 3. For each family I give what the code adds and why W
satisfies it. I re-derived Lemma 2, Lemma 3 and Corollary 4 independently and found them
correct.

- **E1** (l. 184): unit clauses x_{i,i+1 mod M}. They hold by (a).
- **E2** (l. 189–194):
  - at least one vertex per position, and pairwise at most one;
  - pairwise "a vertex takes at most one position of C_L".

  They hold because the C_L are cycles of distinct vertices.
- **E3** (l. 195–203): for every position i, with j = (i+1) mod L, and every ordered pair u ≠ v,
  t ↔ (Y[i][u] ∧ Y[j][v]) and t → x_uv. The closing step L−1 → 0 is included, so E2 and E3 force
  a genuine L-cycle.
- **E4** (l. 204–207):
  - ¬Y[0][v] ∨ ¬Y[i][u] for u < v and i ≥ 1, so c_0 = min C_L;
  - ¬Y[1][v] ∨ ¬Y[L−1][u] for u < v, so c_1 < c_{L−1}.

  This is exactly Lemma 3 (d), which is only a choice of starting point and direction.
- **E5** (l. 209–214): for every non-base pair, ¬x_uv ∨ ⋁ t over both orientations, every
  L < M in T and every position. By (b), with C_M equal to the base cycle, every non-base edge
  of W lies on some C_L with L < M. Base pairs are rightly exempt.
- **E6a, dihedral** (l. 251–274).
  - `order` is the row-major order of the pairs, the same order as Lemma 3 (c) and the proof of
    Corollary 4.
  - For each of the 2M − 1 non-trivial σ (v ↦ ±v + r mod M on 0..M−1, identity on M..n−1), the
    code compares A_uv = x_uv with B_uv = x_{σ(u)σ(v)}, that is B = x(σ⁻¹W). As σ runs over
    D_M∖{id}, so does σ⁻¹, so this is exactly Corollary 4 (1). Coordinates where A and B are the
    same variable are dropped; they cannot be the first difference.
  - The encoding is: e_0 = true; clause e_i → (A_i ∨ ¬B_i); definition e_{i+1} ← e_i ∧ (A_i ↔ B_i),
    in this one direction only. The e variables occur only negatively elsewhere. So the chain is
    satisfiable **iff** A ≥_lex B:
    - if A ≥_lex B, set e_i = "A and B agree on positions < i";
    - if A <_lex B, the e's are forced true up to the first difference i, and the clause at i
      fails.
- **E6b, row order** (l. 224–243): for j = M..n−2, row_j ≥_lex row_{j+1} on columns 0..M−1, with
  e ↔ "prefix equal" in both directions. I re-derived the interleaving of the coordinates that
  differ between x(W) and x(τ_j W), with τ_j = (j j+1):
  (0,j), (0,j+1), …, (j−1,j), (j−1,j+1), then (j,k), then (j+1,k) for k > j+1. Columns k < M ≤ j
  form a prefix of the first block, so Corollary 4 (2) is right and the code implements it.
- **E6c, used prefix** (l. 216–223): used_j ↔ (j has an edge) for j ≥ M, and
  used_{j+1} → used_j. This is Corollary 4 (2), second half. Its proof is right: the first
  coordinate where x(W) and x(τ_j W) differ involves j, and there x(W) = 0.
- **Simultaneous satisfiability.** E6a, E6b and E6c all follow from one statement,
  x(W) ≥_lex x(γW) for all γ in Γ = D_M × Sym({M..n−1}), with one order (row-major). Lemma 3
  takes W to be the lex-maximum of the Γ-orbit of an edge-minimal witness whose chosen M-cycle
  has been relabelled 0..M−1.
  - Γ maps the base edge set onto itself, so (a) and (b) survive, and W is still edge-minimal.
  - So one labelled witness satisfies all of E1–E7 together with every cut.
  - The header comment (F3) of `cyclesat.cpp` justifies the extra-vertex rule differently ("sort
    them; ties: used first"). That argument alone would not justify combining the rule with the
    dihedral one: sorting after choosing the dihedral image can break dihedral maximality, and
    vice versa. The right justification is the comment at l. 244–250 and Lemma 3 (c). This is a
    documentation problem only (D3).
  - **Tested directly** (T1, §7): 17,538 Γ-lex-leader labellings of edge-minimal witnesses were
    all accepted by the real `Encoder`, with every edge variable fixed by assumptions. Of 15,550
    non-leader labellings from the same orbits, 15,546 were rejected. So the test is sensitive,
    and the constraints are, as expected, slightly weaker than full lex-leadership.
- **E7** (l. 275–284): if 3 ∉ T, a clause for every triple. If 4 ∉ T, three clauses per 4-set,
  one for each of the three 4-cycles (abcd), (abdc), (acbd), which are all the Hamiltonian
  cycles of K_4. W has no cycle of a length outside T.
- **EAGER5** (l. 285–298, off by default): the 12 = 4!/2 cyclic orders with vv[0] first and one
  orientation (`p[0] < p[3]`); the `continue` inside the do-while advances the permutation
  correctly. Sound.

## 2. The lazy loop (l. 303–345)

- **No false "realizable".** A witness is accepted only if `s1 == T` (l. 330–332), where s1 is
  the subset-DP spectrum of the model graph. That spectrum is exact (argued below and tested in
  T2).
- **Cuts are sound whatever the model.** Each recorded sequence:
  - consists of distinct vertices;
  - has consecutive vertices adjacent, including the closing pair;
  - has length (its number of vertices) not in T.

  "Not all edges of this cycle" therefore excludes only graphs that contain a forbidden cycle.
  Even if the model were misread through `val()`, the cuts would stay sound; only termination
  would be at risk. W satisfies every cut.
- **`forb_dfs` (l. 129–158) is exhaustive.**
  - From each s it enumerates all simple paths through vertices > s; `used` is restored when a
    frame is popped.
  - A cycle is recorded when the last vertex is adjacent to s, with len = depth + 1 vertices;
    the filter path[1] < w records each cycle once.
  - If the 200,000-step budget is exceeded, it returns false; the partial list is discarded and
    the subset DP runs instead.
  - The test `used & (1<<w)` can never fire, because `ext` already excludes used vertices. It is
    harmless.
- **Subset DP (l. 75–126).**
  - reach[mask] is the set of endpoints of simple paths from s (local bit 0) that cover exactly
    `mask`. Masks increase, so every predecessor is final when it is read.
  - There is a k-cycle, with k = popcount(mask), exactly when one of those endpoints is adjacent
    to s.
  - Reconstruction steps back to a predecessor in reach[mask∖{v}] that is adjacent to v. One
    always exists by construction, and reach[X] never contains bit 0 when X ≠ {s}. So the walk
    ends at s after exactly k pushes.
  - Checked on 1,861,388 reported cycles (T2).
- **Lengths and masks.**
  - Bit L means length L everywhere; in both routines the length is the number of vertices.
  - Candidates are the multiples of 8 below 2^{n+1}.
  - `verify_witnesses.py` tests `mask & 0b111 == 0`, which is correct under Python precedence,
    and `mask < 2^{n+1}`.
- **Termination.** Each cut is falsified by the current model.
- **Second in-program check (`spectrum_dfs`).** It has a budget of 5·10⁷ steps and is skipped
  silently when the budget is exceeded. That happened on 12 of 500 random dense graphs with
  14–16 vertices (T2). Until f91082d its step counter was a non-thread-local static shared by
  all worker threads (P4, now fixed).

## 3. Code against proof.md: discrepancies

Everything §2 states about the procedure matches the code:

- E1–E7;
- the normalisation;
- "at most 1024 per round", now a tuning parameter;
- depth-first search with the DP fallback;
- CaDiCaL 3.1.1. I checked this by linking the library: `cadical-3.1.1-601d873`.

The discrepancies:

- **D1. The driver is not described.** Theorem 5 is about one decision, but f(n) is assembled
  from four things that proof.md does not describe:
  - R(n−1), read from `OUTDIR/R<n−1>.txt` and trusted without re-checking;
  - the optional random exploration (RANDOM_SAMPLES), whose witnesses are certified by the DP
    only;
  - the candidates, which are the non-empty subsets of {3..n} not yet in R;
  - since f91082d, decisions read back from `ckpt<n>.txt` (witnesses re-checked by the DP,
    "not realizable" answers trusted).

  A paragraph is needed. It should give the argument of §5 and state whether RANDOM_SAMPLES and
  checkpoints were used for each n.
- **D2. "Every witness is re-checked inside the program by the subset dynamic programme and the
  depth-first enumeration" is overstated.**
  - The DFS check is skipped silently beyond 5·10⁷ steps (T2).
  - Up to 1a97d1e, with THREADS > 1, the shared counter made skipping unpredictable (P4).
  - Witnesses from random exploration and from the checkpoint get the DP only.
  - Witnesses loaded from R(n−1) are not re-checked at all.

  Only `verify_witnesses.py`, run on the final file, checks every witness twice.
- **D3.** The header comment (F3) of `cyclesat.cpp` gives the sorting justification; see §1.
- **D4. Gaps in the proof of Theorem 5.**
  - It does not mention the auxiliary variables (used_j and the e-chains), which must be set in
    the satisfying assignment.
  - It does not say how ≥_lex is encoded; the dihedral chains use a one-directional definition.

  Both encodings are exact (§1). One sentence is enough.
- **D5. Switches not in proof.md:** NODIHEDRAL, MAXCUT, EAGER5 and `-bench`. The defaults
  coincide with the proof (dihedral on, 1024, no eager 5-cycles), and every switch is sound. They
  work by presence: `NODIHEDRAL=0` disables the dihedral constraints and `EAGER5=0` enables the
  5-cycle clauses.
- **D6. Provenance.**
  - `code/cyclesat` (18:49) has `__TEXT`/`__DATA` sections identical to a fresh build of
    7c7e7a6.
  - `code/cyclesat_bench` is identical to a build of 1a97d1e.
  - Their default behaviour is the same, except MAXCUT 64 instead of 1024.
  - I did not identify the binary used for the n = 17 restart.

  §3 should name, for each n, the commit and the SHA-256 of the binary, and whether a checkpoint
  was resumed.

## 4. Edge cases and switches

- **T = {M}:** answered without SAT, with witness C_M. When M < n the set is already in R(n−1),
  so in the driver only M = n reaches this branch.
- **M = n:** no extra vertices, so no used/row constraints, only the dihedral ones. Covered by
  the all-subsets test.
- **M < n with several extra vertices** is exercised in three ways:
  - by deciding at order n every set of R(n−1), which the driver itself never re-decides: all
    accepted, n ≤ 12;
  - by T1, with up to 8 extra vertices;
  - in particular by 1,425 T1 cases with at least 2 non-isolated extra vertices.
- **Small n:** n = 3..8 agree with the brute force. With nmin ≤ 3 the run starts at n = 3 with
  R = {∅}; f(0..2) is not written out.
- **MAXCUT ≤ 0 or non-numeric:** no cut is ever produced, and the first model with a forbidden
  cycle aborts with "witness check failed" and exit 1. Not silent.
- **`-bench`:**
  - it uses the same `decide()`;
  - masks are not validated: mask 0 calls `__builtin_clz(0)`, which is undefined behaviour (the
    run printed "0 0"), and masks with bits 0–2 abort;
  - none of this affects the counts.
- **No guard n ≤ MAXN = 20.** The arrays are fixed-size; n ≤ 17 is fine by reading.

## 5. Driver, files, checkpoints, threads

- **Candidates, counting, output.** Correct. `R<n>.txt` and `stats<n>.txt` are written only
  after every candidate of order n has a result.
- **The seed file `R<n−1>.txt`.**
  - Missing lines are harmless: those sets become candidates again and are found realizable.
    Tested by deleting 19 of 133 lines of R10: R11 came out identical.
  - Extra lines are trusted. A bogus {3,10} line gives a(11) = 248.
  - A duplicated mask silently replaces a correct witness: the later line wins.
  - `verify_witnesses.py` caught both cases.
  - `R<n>.txt` is not written atomically (no write to a temporary file and rename). A torn file
    can only lose sets or break witnesses, and both are caught as above.
- **Why f(N) depends only on the final run.**
  - Every line of `R<N>.txt` is checked by `verify_witnesses.py` (soundness, inherited sets
    included).
  - Every non-empty subset of {3..N} that is not listed was absent from the loaded R(N−1) and
    from the random hits. So it was an order-N candidate whose answer was "not realizable",
    either computed in the final run or read back from `ckpt<N>.txt`.
- **Checkpoints (new in f91082d).** Tested in T6:
  - a run killed with SIGKILL in the middle of n = 12 and restarted gives an identical R12;
  - a torn last line is dropped and the file truncated, giving an identical R12;
  - a corrupted witness in an `ok=1` line is rejected ("bad witness", exit 1);
  - a mask that is not a candidate is rejected.

  The remaining weaknesses are listed as P2.
- **Threads.**
  - Each worker has its own `SubsetDP` and `Solver`.
  - `res` is written at distinct indices; `done[]` is written before the threads start; `next`
    is atomic.
  - The checkpoint is written under a mutex; random exploration uses a mutex.
  - The configuration statics are read-only once the threads start.
  - `dfs_steps` is `thread_local` since f91082d.

## 6. The Python scripts

- **`verify_witnesses.py`** is correct. For each line it checks:
  - distinct masks;
  - lengths in 3..n;
  - at most n distinct vertices (the right notion, by Lemma 1);
  - no loops and no multi-edges;
  - the spectrum, both with `networkx.simple_cycles` (networkx 3.7 supports undirected graphs)
    and with its own DFS.

  It ignores the order field. It is a **soundness-only** check: it cannot detect missing sets,
  so P1 and P2 pass it. Its cost is exponential on dense witnesses, which is no problem for the
  sparse witnesses produced with phase −x.
- **`compare_families.py`** is correct; it compares sets. In the `|` format with n given, it
  filters by the number of witness vertices. That filter is conservative: a non-minimal witness
  drops the set and the result is DIFFERENT, never a false IDENTICAL. Malformed lines make it
  crash rather than being misread.

## 7. Experiments

All single-threaded, under `nice -n 10`.

| # | Experiment | Result |
|---|---|---|
| T0 | Main mode n = 3..12, no sampling, reviewed version and HEAD | f = 2, 4, 6, 11, 21, 40, 75, 133, 247, 467 (n = 12: about 16 s); R10–R12 identical between versions |
| T0b | Same with RANDOM_SAMPLES = 20000, n ≤ 11 | identical families; `verify_witnesses.py` passes |
| T3 | **Independent brute force** n ≤ 8: for each M, every graph that contains the cycle 0..M−1 and has no longer cycle (include/exclude search with pruning) | identical to R(3..8) set by set |
| T4 | `-bench` on **every** non-empty subset of {3..n} at order n, n = 5..12 (HEAD: n = 11, 12) | accepted = R(n)∖{∅} exactly (n = 12: 466 of 1023) |
| T4b | T4 with NODIHEDRAL, MAXCUT = 1, EAGER5, n = 8..11 | identical decisions |
| T1 | Lex-leader test with the real `Encoder` (repository file `#include`d): random graph → T = CS(G) → edge-minimal → for each M-cycle (up to 6) relabel → Γ-lex-leader → all x fixed as assumptions → `solve()`; n = 7..12, 23 runs, two generators | **17,538 / 17,538 leaders SAT**; non-leader controls rejected 15,546 / 15,550; 1,425 cases with at least 2 non-isolated extra vertices |
| T2 | Real `forb_dfs` (budgets 200000, 50, 1; max_out 1 and 64), DP fallback, DP reconstruction and `spectrum_dfs` against my own spectrum on 35,500 random graphs, n = 3..16, densities 0–0.5 | 0 errors; 1,861,388 reported cycles checked to be real cycles of forbidden length; 86,281 forced DP fallbacks; `spectrum_dfs` over budget on 12 graphs |
| T5 | AddressSanitizer + UndefinedBehaviorSanitizer build: main mode n ≤ 10 with sampling; `-bench` at n = 11 | no reports; identical decisions |
| T6 | Checkpoint (HEAD): SIGKILL then resume / torn last line / corrupt witness / complete checkpoint already present / one `ok=1` line changed to `0` | identical / identical / exit 1 / **nothing recomputed, 0.0 s** / **a(12) = 466, and `verify_witnesses.py` passes** |
| T7 | Misuse: THREADS = 0 or `-j1` (both versions) | **a(n) = 1, exit 0, `verify_witnesses.py` passes**, empty checkpoint |
| T8 | Seed file: 19 lines deleted / bogus {3,10} line / duplicate mask 40 with a bogus witness | identical R11 / a(11) = 248 / witness replaced; `verify_witnesses.py` catches both bad ones |
| T9 | MAXCUT = 0 or `abc`; `-bench` mask with bit 1 | abort "witness check failed" (not silent) |

## 8. Problems, ranked by severity

None of them changes the values under correct use.

- **P1 (medium-low; silent undercount on misuse).**
  - **Cause.** `threads = atoi(argv[3])` (l. 382) is not validated. With THREADS ≤ 0, or a
    non-numeric argument such as `-j8` (`atoi` gives 0), no worker runs (l. 490).
  - **Effect.** Every candidate keeps the default `Result{ok=false}`. The program writes
    `R<n>.txt` and `stats<n>.txt` and exits with status 0.
  - **Failure scenario.** `cyclesat 17 17 -j8 data` prints a(17) = 5947 (+ random hits) with
    `sat_new=0`, and `verify_witnesses.py R17.txt 17` passes. It shows only through the 0.0 s
    times and an empty `ckpt17.txt`.
  - **Fix.** Reject threads < 1. Keep a "decided" flag per candidate and refuse to write output
    while any candidate is undecided. Add a protocol check: the number of checkpoint lines
    equals the number of candidates.
- **P2 (medium-low; checkpoint trust and provenance, new in f91082d).**
  - **(a) "Not realizable" lines are trusted.** Unavoidable, since UNSAT cannot be re-checked
    cheaply. But the file records neither the binary, nor the switches, nor the seed R(n−1), so a
    stale or foreign `ckpt<n>.txt` in OUTDIR is reused silently. Demonstrated: one line changed
    from 1 to 0 gives a(12) = 466, and `verify_witnesses.py` passes.
  - **(b) A re-run in the same OUTDIR recomputes nothing.** Its output ("resumed 777
    decisions", wall 0.0 s, the stored `sat_cpu`) can be mistaken for a reproduction.
  - **(c) No lock against two concurrent runs on the same OUTDIR and n.** A record torn by a
    kill in one process can end up in the middle of the file. On a later resume it may be
    misparsed: a torn `12` followed by `48 0 …` reads as `1248 0 …`, an unverified UNSAT for
    another mask whenever 1248 is a candidate.
  - **Fix.** Write a header line (commit or binary SHA-256, n, switches, SHA-256 of
    `R<n−1>.txt`, RANDOM_SAMPLES, THREADS) and refuse to resume on any mismatch. Take an
    exclusive lock file. Add a per-record checksum. Reject conflicting duplicates. Require a
    fresh OUTDIR for the reproduction commands in proof.md §3.
- **P3 (low; the seed `R<n−1>.txt` is trusted).**
  - **Effect.** Bogus lines inflate f(n), and duplicates replace witnesses (T8).
  - **Mitigation.** `verify_witnesses.py` on the final file catches both.
  - **Fix.** Re-check loaded witnesses with the DP and reject duplicate or out-of-range masks.
- **P4 (low; fixed in f91082d).**
  - **Cause.** `static long long dfs_steps` was shared by all worker threads. That is a data
    race, formally undefined behaviour.
  - **Effect.** The DFS re-check was skipped unpredictably, or a truncated spectrum caused a
    spurious "witness check failed" abort.
  - **Why the values are safe.** It could not change a count, because the accepting DP check is
    exact and per-thread. So the R(13..16) data computed with the racy binary are unaffected.
  - Verified by reading that `thread_local` removes the race.
- **P5 (low, documentation):** D2, the re-check claim.
- **P6 (low, documentation):** D1, the undescribed driver, plus the dependency argument of §5.
- **P7 (low, documentation):** D3, the header comment (F3), and D4, the auxiliary variables and
  the encoding of ≥_lex.
- **P8 (information):**
  - D5, switch semantics;
  - no input validation in `-bench` (mask 0 is undefined behaviour);
  - no n ≤ MAXN guard;
  - D6, provenance of the binaries.

## 9. Residual risks (not removable by this review)

- **R1. The SAT solver.** UNSAT answers carry no certificate (no DRAT/LRAT/incremental proof).
  A CaDiCaL bug in incremental mode would go unnoticed by every check here; the code adds clauses
  after `solve()` without freezing, which relies on CaDiCaL's clause restoration. Mitigations:
  - the independent program (not reviewed by me);
  - re-solving the order-17 UNSAT decisions with another solver on the same CNF plus the
    recorded cuts;
  - proof logging, if the incremental proof formats of recent CaDiCaL versions (IDRUP/LIDRUP)
    are available in 3.1.1. I did not check this.
- **R2. The mathematics is a hand proof.** I found Lemmas 2–3 and Corollary 4 correct, and T1
  tests the exact claim the encoding relies on. T1 and T4 go up to n = 12 only. The code paths
  for n = 13..17 are the same (MAXN = 20, u32 masks), but I did not exercise them.
- **R3. Independence.** My brute force reaches only n = 8. For 9 ≤ n ≤ 12 the evidence is the
  known values plus internal consistency (T4, T4b), not an independent set-by-set comparison.

The citations (OEIS A399654, Manyama, Boutarin) were not checked; that was out of scope, and I
used no network.

## Appendix: test programs

These are the files used for T3, T1 and T2. They `#include` the repository's `cyclesat.cpp`
directly, so they exercise the real code rather than a copy. Build them like the program:

```
c++ -O2 -std=c++17 -I tools/cadical/src -o test_lex test_lex.cpp tools/cadical/build/libcadical.a -lpthread
```

Usage:

- `test_lex N TRIALS SEED [MODE LMAX]`
- `test_spec NMIN NMAX TRIALS SEED`
- `brute N`

<details><summary><code>brute.cpp</code></summary>

```cpp
// Independent brute force for R(n), n <= 8: for each M, all graphs on n vertices containing the
// cycle 0..M-1 and no cycle longer than M (include/exclude search over the other edges; an edge is
// included only if every cycle it closes has length <= M). Every T with max M has such a witness.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <set>
#include <vector>
typedef uint32_t u32;
static int n, M; static u32 adj[16];
static std::vector<std::pair<int,int>> others; static std::set<u32> fam;
// lengths (vertex counts) of simple u-v paths, as a bitmask
static void paths(int v, int t, u32 used, int k, u32 &out) {
  if (v == t) { out |= 1u << k; return; }
  for (u32 e = adj[v] & ~used; e; e &= e - 1) { int w = __builtin_ctz(e); paths(w, t, used | (1u << w), k + 1, out); }
}
static void rec(size_t i, u32 spec) {
  if (i == others.size()) { fam.insert(spec); return; }
  rec(i + 1, spec);
  int u = others[i].first, v = others[i].second;
  u32 L = 0; paths(u, v, 1u << u, 1, L);   // a u-v path with k vertices closes a k-cycle with edge uv
  L &= ~7u;  // k>=3 (k=2 would be the edge itself, absent)
  if (L >> (M + 1)) return;                 // would create a cycle longer than M
  adj[u] |= 1u << v; adj[v] |= 1u << u;
  rec(i + 1, spec | L);
  adj[u] &= ~(1u << v); adj[v] &= ~(1u << u);
}
int main(int argc, char **argv) {
  n = atoi(argv[1]);
  fam.insert(0);
  for (M = 3; M <= n; M++) {
    for (int i = 0; i < n; i++) adj[i] = 0;
    for (int i = 0; i < M; i++) { int a = i, b = (i + 1) % M; adj[a] |= 1u << b; adj[b] |= 1u << a; }
    others.clear();
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if (!((adj[u] >> v) & 1)) others.push_back({u, v});
    rec(0, 1u << M);
  }
  for (u32 m : fam) printf("%u\n", m);
  fprintf(stderr, "n=%d |R|=%zu\n", n, fam.size());
}
```

</details>

<details><summary><code>test_lex.cpp</code></summary>

```cpp
// Direct test of Lemma 3 / Corollary 4 against the REAL encoder of code/cyclesat.cpp.
// For random graphs G on n vertices: T = CS(G) (own DFS), make G edge-minimal, then for EVERY
// M-cycle of the minimal witness (as base), relabel, take the lex-largest image under
// Gamma = D_M x Sym(M..n-1) in row-major pair order, fix all edge variables by assumptions and
// require SAT. Negative control: a random element of the orbit (not the leader) is also tried.
#define main cyclesat_original_main
#include "code/cyclesat.cpp"
#undef main
#include <set>
typedef unsigned __int128 u128;
static int N, MODE = 0, LMAX = 5;
// own spectrum: DFS over simple paths from min vertex
static void dfsS(const u32 *a, int s, int v, u32 used, int len, u32 &sp) {
  if (len >= 3 && ((a[v] >> s) & 1)) sp |= 1u << len;
  for (u32 e = a[v] & ~used & ~((2u << s) - 1); e; e &= e - 1) { int w = __builtin_ctz(e); dfsS(a, s, w, used | (1u << w), len + 1, sp); }
}
static u32 spec(const u32 *a) { u32 sp = 0; for (int s = 0; s < N; s++) dfsS(a, s, s, 1u << s, 1, sp); return sp; }
// all M-cycles (as vertex sequences, min vertex first, one orientation)
static void cycM(const u32 *a, int s, int v, u32 used, int len, int M, std::vector<int> &path, std::vector<std::vector<int>> &out) {
  if (len == M) { if (((a[v] >> s) & 1) && path[1] < v) out.push_back(path); return; }
  for (u32 e = a[v] & ~used & ~((2u << s) - 1); e; e &= e - 1) { int w = __builtin_ctz(e); path.push_back(w); cycM(a, s, w, used | (1u << w), len + 1, M, path, out); path.pop_back(); }
}
static int pidx[MAXN][MAXN]; static int NP;
static u128 xvec(const u32 *a) { // bit (NP-1-idx) for pair idx in row-major order -> numeric order = lex order
  u128 x = 0; for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if ((a[u] >> v) & 1) x |= (u128)1 << (NP - 1 - pidx[u][v]); return x; }
static void apply(const u32 *a, const int *g, u32 *b) { for (int i = 0; i < N; i++) b[i] = 0; for (int u = 0; u < N; u++) for (u32 e = a[u]; e; e &= e - 1) { int v = __builtin_ctz(e); b[g[u]] |= 1u << g[v]; } }
static int check(u32 T, int M, const u32 *a) { // 10 = SAT, 20 = UNSAT with edges fixed
  CaDiCaL::Solver S; Encoder E; E.n = N; E.M = M; E.T = T; E.S = &S; E.encode();
  for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) S.assume(((a[u] >> v) & 1) ? E.ev[u][v] : -E.ev[u][v]);
  return S.solve();
}
int main(int argc, char **argv) {
  N = atoi(argv[1]); int trials = atoi(argv[2]); unsigned seed = atoi(argv[3]); if (argc > 4) MODE = atoi(argv[4]); if (argc > 5) LMAX = atoi(argv[5]);
  NP = 0; for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) pidx[u][v] = NP++;
  std::mt19937 rng(seed);
  long tested = 0, leaderSAT = 0, leaderUNSAT = 0, ctrlTried = 0, ctrlUNSAT = 0, withExtra = 0, withIsolated = 0, with2used = 0;
  std::set<u32> Ts;
  for (int t = 0; t < trials; t++) {
    u32 a[MAXN] = {};
    // random sparse-ish graph: random cycle(s) + random chords + random pendant structures
    int k = 3 + rng() % (N - 2); std::vector<int> perm(N); for (int i = 0; i < N; i++) perm[i] = i; std::shuffle(perm.begin(), perm.end(), rng);
    auto add = [&](int x, int y) { if (x != y) { a[x] |= 1u << y; a[y] |= 1u << x; } };
    if (MODE == 0) {
      for (int i = 0; i < k; i++) add(perm[i], perm[(i + 1) % k]);
      int ch = rng() % 5; for (int c = 0; c < ch; c++) add(perm[rng() % k], perm[rng() % k]);
      int ex = rng() % (N - k + 1); for (int j = 0; j < ex; j++) { int v = perm[k + j]; int d = 1 + rng() % 3; for (int q = 0; q < d; q++) add(v, perm[rng() % (k + j)]); }
    } else {
      // union of 2..5 random cycles of length 3..LMAX on random vertex subsets of all N vertices
      int nc = 2 + rng() % 4;
      for (int c = 0; c < nc; c++) { int L = 3 + rng() % (LMAX - 2); std::shuffle(perm.begin(), perm.end(), rng); for (int i = 0; i < L; i++) add(perm[i], perm[(i + 1) % L]); }
    }
    u32 T = spec(a); if (!T || T == (1u << (31 - __builtin_clz(T)))) continue;
    int M = 31 - __builtin_clz(T);
    // edge-minimal: one pass in random order suffices (non-deletable edges stay non-deletable)
    std::vector<std::pair<int,int>> es; for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if ((a[u] >> v) & 1) es.push_back({u, v});
    std::shuffle(es.begin(), es.end(), rng);
    for (auto &e : es) { a[e.first] &= ~(1u << e.second); a[e.second] &= ~(1u << e.first); if (spec(a) != T) { a[e.first] |= 1u << e.second; a[e.second] |= 1u << e.first; } }
    if (spec(a) != T) { printf("minimisation bug\n"); return 1; }
    std::vector<std::vector<int>> cycles; std::vector<int> path;
    for (int s = 0; s < N; s++) { path = {s}; cycM(a, s, s, 1u << s, 1, M, path, cycles); }
    if (cycles.empty()) { printf("no M-cycle?\n"); return 1; }
    if (cycles.size() > 6) { std::shuffle(cycles.begin(), cycles.end(), rng); cycles.resize(6); }
    for (auto &C : cycles) {
      // relabel: C -> 0..M-1, the rest -> M..N-1 in random order
      int g0[MAXN]; std::vector<bool> inC(N, false); for (int i = 0; i < M; i++) { g0[C[i]] = i; inC[C[i]] = true; }
      std::vector<int> rest; for (int v = 0; v < N; v++) if (!inC[v]) rest.push_back(v); std::shuffle(rest.begin(), rest.end(), rng);
      for (size_t i = 0; i < rest.size(); i++) g0[rest[i]] = M + i;
      u32 W0[MAXN]; apply(a, g0, W0);
      int nextra = N - M; if (nextra) withExtra++;
      bool iso = false; int nonisoX = 0; for (int v = M; v < N; v++) { if (!W0[v]) iso = true; else nonisoX++; } if (iso) withIsolated++; if (nonisoX >= 2) with2used++;
      // lex-leader over Gamma
      std::vector<int> ep(nextra); for (int i = 0; i < nextra; i++) ep[i] = M + i;
      u128 best = 0; u32 bestW[MAXN] = {}; std::vector<std::vector<u32>> orbit_sample;
      do {
        for (int refl = 0; refl < 2; refl++) for (int r = 0; r < M; r++) {
          int g[MAXN]; for (int v = 0; v < M; v++) g[v] = ((refl ? (M - v) % M : v) + r) % M; for (int i = 0; i < nextra; i++) g[M + i] = ep[i];
          u32 b[MAXN]; apply(W0, g, b); u128 xv = xvec(b);
          if (xv > best) { best = xv; for (int i = 0; i < N; i++) bestW[i] = b[i]; }
          if (orbit_sample.size() < 64 || rng() % 64 == 0) { std::vector<u32> bb(b, b + N); if (orbit_sample.size() < 64) orbit_sample.push_back(bb); else orbit_sample[rng() % 64] = bb; }
        }
      } while (std::next_permutation(ep.begin(), ep.end()));
      tested++; Ts.insert(T);
      int r = check(T, M, bestW);
      if (r == 10) leaderSAT++; else { leaderUNSAT++; printf("COUNTEREXAMPLE: T=%u M=%d leader rejected; edges:", T, M); for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if ((bestW[u] >> v) & 1) printf(" %d-%d", u, v); printf("\n"); }
      // negative control: a random orbit element that is not the leader
      auto &o = orbit_sample[rng() % orbit_sample.size()];
      if (xvec(o.data()) != best) { ctrlTried++; if (check(T, M, o.data()) == 20) ctrlUNSAT++; }
    }
  }
  printf("n=%d: leader tests=%ld SAT=%ld UNSAT=%ld | distinct T=%zu | with extra vertices=%ld, with isolated extra=%ld, with >=2 non-isolated extra=%ld | control (non-leader) tried=%ld rejected=%ld\n",
         N, tested, leaderSAT, leaderUNSAT, Ts.size(), withExtra, withIsolated, with2used, ctrlTried, ctrlUNSAT);
}
```

</details>

<details><summary><code>test_spec.cpp</code></summary>

```cpp
// Unit tests of the REAL search routines of code/cyclesat.cpp against an independent spectrum.
#define main cyclesat_original_main
#include "code/cyclesat.cpp"
#undef main
static int N;
static void dfsS(const u32 *a, int s, int v, u32 used, int len, u32 &sp) {   // own: paths from s via vertices > s
  if (len >= 3 && ((a[v] >> s) & 1)) sp |= 1u << len;
  for (u32 e = a[v] & ~used & ~((2u << s) - 1); e; e &= e - 1) { int w = __builtin_ctz(e); dfsS(a, s, w, used | (1u << w), len + 1, sp); }
}
static u32 myspec(const u32 *a, int n) { u32 sp = 0; for (int s = 0; s < n; s++) dfsS(a, s, s, 1u << s, 1, sp); return sp; }
static bool is_cycle(const u32 *a, const std::vector<int> &c, int n) {
  int L = c.size(); if (L < 3) return false; u32 seen = 0;
  for (int v : c) { if (v < 0 || v >= n || ((seen >> v) & 1)) return false; seen |= 1u << v; }
  for (int i = 0; i < L; i++) if (!((a[c[i]] >> c[(i + 1) % L]) & 1)) return false;
  return true;
}
int main(int argc, char **argv) {
  int nmin = atoi(argv[1]), nmax = atoi(argv[2]), trials = atoi(argv[3]); std::mt19937 rng(atoi(argv[4]));
  SubsetDP dp; long bad = 0, tests = 0, fallbacks = 0, dfsskip = 0, cycles_checked = 0;
  for (int t = 0; t < trials; t++) {
    int n = nmin + rng() % (nmax - nmin + 1); N = n;
    u32 a[MAXN] = {}; double p = (rng() % 100) / 100.0 * 0.5;
    for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if ((rng() % 1000) < p * 1000) { a[u] |= 1u << v; a[v] |= 1u << u; }
    u32 S = myspec(a, n);
    // allowed: random subset of {3..n}
    u32 allowed = (rng() & ((2u << n) - 1)) & ~7u; if (rng() % 4 == 0) allowed = S;   // sometimes exactly the spectrum
    bool has_forb = (S & ~allowed) != 0;
    // (1) DP spectrum
    u32 s1 = dp.run(a, n, 0xffffffffu, 0, nullptr); tests++;
    if (s1 != S) { bad++; printf("DP spectrum wrong n=%d\n", n); }
    // (2) spectrum_dfs (single thread)
    long long s2 = spectrum_dfs(a, n, 50000000LL);
    if (s2 < 0) dfsskip++; else if ((u32)s2 != S) { bad++; printf("spectrum_dfs wrong\n"); }
    // (3) forb_dfs with several budgets and max_out, fallback to DP as decide() does
    for (long long budget : {200000LL, 50LL, 1LL}) for (int mo : {1, 64}) {
      std::vector<std::vector<int>> cyc; bool done = forb_dfs(a, n, allowed, mo, budget, cyc);
      if (!done) { cyc.clear(); dp.run(a, n, allowed, mo, &cyc); fallbacks++; }
      if (has_forb != !cyc.empty()) { bad++; printf("forbidden detection wrong n=%d budget=%lld done=%d\n", n, budget, done); }
      if ((int)cyc.size() > mo) { bad++; printf("too many cycles\n"); }
      for (auto &c : cyc) { cycles_checked++; if (!is_cycle(a, c, n) || ((allowed >> c.size()) & 1)) { bad++; printf("reported cycle invalid or allowed (len %zu)\n", c.size()); } }
    }
    // (4) DP reconstruction directly, all forbidden lengths requested
    { std::vector<std::vector<int>> cyc; u32 sp = dp.run(a, n, allowed, 1 << 30, &cyc); if (sp != S) bad++;
      u32 got = 0; for (auto &c : cyc) { cycles_checked++; if (!is_cycle(a, c, n)) { bad++; printf("DP reconstructed non-cycle\n"); } got |= 1u << c.size(); }
      if (got != (S & ~allowed)) { bad++; printf("DP reconstruction misses lengths: got %u want %u\n", got, S & ~allowed); } }
  }
  printf("n in [%d,%d]: graphs=%ld errors=%ld forced DP fallbacks=%ld spectrum_dfs over budget=%ld reported cycles verified=%ld\n", nmin, nmax, tests, bad, fallbacks, dfsskip, cycles_checked);
}
```

</details>


# Erdős problem #84: the exact number of cycle sets for n = 17

The *cycle set* of a graph is the set of lengths of its cycles. Erdős and Faudree asked how
many different cycle sets the graphs on n vertices have; call this number f(n) (OEIS
[A399654](https://oeis.org/A399654); [erdosproblems.com/84](https://www.erdosproblems.com/84)).
Question 1, f(n) = o(2^n), was settled by Verstraëte (2004); question 2, whether
f(n)/2^{n/2} → ∞, is open.

This repository contains a new exact value,

> **f(17) = 11273,**

and an independent recomputation of f(n) for every n ≤ 16, with the complete family of cycle
sets for each n and a witness graph for every set. The value for n = 17 is computed by two
programs written independently of each other (different encodings, different SAT solvers,
no shared code), which agree set by set.

| n | f(n) | f(n)/2^{n/2} | new sets containing n | other new sets |
|---|------|--------------|------------------------|----------------|
| 13 | 878 | 9.70 | 271 | 140 |
| 14 | 1644 | 12.84 | 472 | 294 |
| 15 | 3152 | 17.41 | 935 | 573 |
| 16 | 5947 | 23.23 | 1669 | 1126 |
| **17** | **11273** | **31.14** | 3164 | 2162 |

Previously known: f(n) for n ≤ 12 from S. Manyama's OEIS entry A399654 (for n ≤ 10 also in
A. Dunås's 2026 Uppsala report) and f(13), …, f(16) from P. Boutarin (OEIS, November 2026).
Our families for n = 13..16 coincide set by set with Boutarin's published list of witnesses.
Small values such as these do not decide question 2.

## Certificates and formal proof

The [audit supplement](AUDIT.md) gives a Lean proof of the mathematical
reduction, including the simultaneous symmetry rules. All 21,495 negative
decisions at order 17 were rerun with checked incremental proofs, and every
lazy clause was checked for a single cycle of forbidden length. A separate
Python specification compares all static clauses of the
[six downloadable proof pairs](https://github.com/jrusakie/erdos84-cycle-sets/releases/tag/audit-17).
The [manual verification workflow](.github/workflows/lean.yml) checks those
pairs and replays the Lean modules. The exact numerical count is computational.

## Method (details and proofs in [`proof.md`](proof.md))

For each n we decide, for every subset T of {3, …, n} that is not already realizable with
n − 1 vertices, whether some graph on n vertices has cycle set exactly T.

- An edge-minimal witness is the union of one cycle of each length in T (edge lemma, as in
  Manyama's programs for A399654).
- A longest such cycle can be labelled 0, 1, …, M−1, and the witness can be chosen
  lexicographically largest in its orbit under the symmetries of that cycle and of the other
  vertices; this justifies the symmetry-breaking constraints.
- The SAT formula asks for the long cycle, one cycle of every other length of T, every edge on
  one of these cycles, and the symmetry constraints. Cycles of lengths outside T are excluded
  lazily: each model is searched exhaustively, and every forbidden cycle found becomes the
  clause "not all edges of this cycle". UNSAT proves that T is not realizable; a model without
  forbidden cycles is a witness.

## Verification

- **Program A** (`code/cyclesat.cpp`, C++ with CaDiCaL 3.1.1): the method above, with
  position variables for the cycles.
- **Program B** (`programB/`, C++ with MiniSat; Glucose as a second solver for n ≤ 16):
  written by a separate agent that never saw program A. It uses arc and rank variables for the
  cycles, gluing of two smaller witnesses at a vertex, a parity lemma and further constraints,
  all proved in `programB/README.md`.
- Both programs give the same family for every n ≤ 17, and at n = 17 both reject exactly the
  same 21,495 sets (`python -I code/compare_families.py data/R17_programA.txt data/R17_programB.txt`).
- Every witness graph is checked by `code/verify_witnesses.py` with `networkx.simple_cycles`
  and an independent depth-first enumeration, besides the internal checks of both programs. This
  alone shows f(17) ≥ 11273.
- An independent hostile review of program A and of `proof.md`, with a response, is in
  `reviews/`.

## Data

`data/` holds, for n = 13..17, the family R(n) from each program and per-candidate logs:

- `R<n>_programA.txt`: one line per realizable set: the set as a bitmask (bit L for length L),
  the order at which it first appears, and the edges of a witness;
- `R<n>_programB.txt`: the same without the order;
- `stats<n>_programA.txt`: every candidate decided at order n: mask, realizable (1/0), SAT
  rounds, cuts, seconds;
- `log<n>_programB.tsv`: program B's decisions (method, rounds, time, witness);
- `SHA256SUMS`: checksums of all of these.

## Reproducing

Program A (C++17 and CaDiCaL 3.1.1):

```bash
git clone https://github.com/arminbiere/cadical.git tools/cadical
(cd tools/cadical && git checkout 601d873c26b9061c6f35a5a39d59a18ed175010e && ./configure && make)
c++ -O2 -std=c++17 -I tools/cadical/src -o code/cyclesat code/cyclesat.cpp \
    tools/cadical/build/libcadical.a -lpthread
mkdir out && ./code/cyclesat 3 17 3 out      # 3 threads
```

On one core of an Apple M5 Pro, n = 17 took 4.8 CPU hours and n ≤ 16 together about 1.7. Use an
empty output directory (a checkpoint is only resumed with `RESUME=1`). To recompute only n = 17, copy `data/R16_programA.txt` to `out/R16.txt` and run `./code/cyclesat 17 17 3 out`.

Program B (MiniSat): see `programB/README.md`; n = 17 took 33 CPU minutes, n ≤ 16 ten.

Checks (Python 3.10+ with networkx 3.x):

```bash
python -I code/compare_families.py data/R17_programA.txt data/R17_programB.txt   # IDENTICAL
python -I code/verify_witnesses.py data/R17_programA.txt 17                     # every witness
```

Certifying the "not realizable" answers of program A (rebuilds each decision with an
incremental proof and checks it with [idrup-check](https://github.com/arminbiere/idrup-check)):

```bash
git clone https://github.com/arminbiere/idrup-check.git tools/idrup-check
(cd tools/idrup-check && git checkout 14ef226689dce88a40ddc7471713687007d44337 && ./configure && make idrup-check)
c++ -O2 -std=c++17 -I tools/cadical/src -I code -o code/idrup_spot code/idrup_spot.cpp \
    tools/cadical/build/libcadical.a -lpthread
mkdir cert && python -I code/certify_unsat.py 17 data/stats17_programA.txt cert cert.log 3
```

## Credits and licence

The approach builds on S. Manyama's programs for A399654
([github.com/manman4/OEIS_03](https://github.com/manman4/OEIS_03/tree/main/399/399654)): the
edge lemma (which he has also formalized in Lean 4) and the SAT scheme of `399654_03.c`
(longest cycle fixed, position variables, lazy exclusion of forbidden cycles; n ≤ 12).
OEIS A399654 (S. Manyama, P. Boutarin); CaDiCaL (A. Biere et al.), MiniSat (N. Eén,
N. Sörensson), Glucose (G. Audemard, L. Simon), networkx. Code: MIT licence.

Work by Juan Rusakiewicz Serna, December 2026. Claude (Anthropic) assisted with
the original computation and review. OpenAI Codex (GPT-6) developed the Lean
proof, the new audit tools and the proof sample, and ran the independent
checks described in [AUDIT.md](AUDIT.md).

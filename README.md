# Counting cycle-length sets on 17 and 18 vertices

**Juan Rusakiewicz Serna** · [Erdős problem 84](https://www.erdosproblems.com/84) · [OEIS A399654](https://oeis.org/A399654)

A cycle-length set records the lengths of all simple cycles in a finite simple undirected graph. The function $f(n)$ counts the distinct sets that occur on $n$ vertices. It includes the empty set. Adding isolated vertices preserves the set.

Two independently implemented searches agree, set for set, on **11,273** realizable sets at order 17 and **21,342** at order 18. [All 44,194 exclusions at order 18 passed independent proof checks](STATUS18.md). The numerical results are computational. The asymptotic question about $f(n)/2^{n/2}$ remains open.

[Proof of the reduction](proof.md) · [Audit at order 17](AUDIT.md) · [Order-18 computation and reproduction](ORDER18.md) · [Data and checksums](data/SHA256SUMS) · [Contributions](CONTRIBUTIONS.md)

## Counts

| Order | Distinct sets | Carried forward | New with an n-cycle | Other new | Excluded |
|---:|---:|---:|---:|---:|---:|
| 13 | 878 | 467 | 271 | 140 | 1,170 |
| 14 | 1,644 | 878 | 472 | 294 | 2,452 |
| 15 | 3,152 | 1,644 | 935 | 573 | 5,040 |
| 16 | 5,947 | 3,152 | 1,669 | 1,126 | 10,437 |
| 17 | 11,273 | 5,947 | 3,164 | 2,162 | 21,495 |
| 18 | 21,342 | 11,273 | 5,731 | 4,338 | 44,194 |

At order 18, the 16 possible lengths from 3 to 18 give 65,536 subsets. Of these, 11,273 were already realizable on 17 vertices. The two programs agree on the classification of every remaining subset. In particular, 4,338 sets first require 18 vertices even though none of them contains 18.

## How to check the result

- **Positive cases.** Each program supplies one witness graph for every realized set. The witness checks use both NetworkX and a separate depth-first traversal. The witnesses alone establish the lower bounds.
- **Negative cases.** Program A uses position variables and CaDiCaL. Program B uses arc and rank variables and MiniSat. Both search for a graph with the prescribed cycles, then exclude any forbidden cycle they find. Program B can also construct witnesses by gluing smaller ones. [The independent proof checks](ORDER18.md) concern Program A.
- **Formal scope.** The [Lean project](lean) proves properties of the mathematical reduction and the conditional counting argument. The solver runs, emitted formulas, witness data and final numerical counts are checked separately.

Quick checks, using Python 3.10 or later from the repository root, compare the two witness families and reproduce the growth table.

```bash
python3 -I code/compare_families.py data/R17_programA.txt data/R17_programB.txt
python3 -I code/compare_families.py data/R18_programA.txt data/R18_programB.txt
python3 -I code/family_stats.py data/R{13,14,15,16,17,18}_programA.txt
python3 -I code/audit_sample.py
python3 -I code/audit18.py
```

The [manual workflow](.github/workflows/lean.yml) requires complete audit records for both orders and checks the archived examples. The [order-17 release](https://github.com/jrusakie/erdos84-cycle-sets/releases/tag/audit-17) provides six proof pairs. The [order-18 sample](data/proofs18) contains three. See [the reproduction notes](ORDER18.md) for solver builds, strict checks and the distinction between records and proofs.

## Earlier values and credit

S. Manyama contributed the early terms of A399654 and a SAT approach to this problem. A. Dunås also computed small cases. P. Boutarin supplied the order-13 through order-16 terms. The families for those orders agree with Boutarin’s witness list. See [the original computation](proof.md) for references and [the contributions statement](CONTRIBUTIONS.md) for the roles of the author, Claude and OpenAI Codex.

Code is distributed under the [MIT licence](LICENSE). See [CITATION.cff](CITATION.cff) for attribution. Please identify the exact revision and audit status when citing the results.

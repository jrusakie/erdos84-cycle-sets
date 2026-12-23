# Contributions and prior work

**Juan Rusakiewicz Serna** directed the project, selected the objective and requested the additional checks and documentation. This statement distinguishes project direction from work performed using AI. No independent human review of the order-18 count is claimed.

## Earlier work

The sequence is [A399654](https://oeis.org/A399654). The [original GitHub discussion](https://github.com/teorth/erdosproblems/issues/290) records earlier computations. S. Manyama's [programs](https://github.com/manman4/OEIS_03/tree/main/399/399654) and proof of the edge lemma informed this approach. In particular, the fixed longest cycle, position variables and lazy exclusion of forbidden cycles have precedents in Manyama's work. The previous terms through 16 include contributions from S. Manyama and P. Boutarin. See [the proof](proof.md) for additional references.

## AI assistance

| Contributor | Work performed |
|---|---|
| Anthropic Claude | Developed the original calculation using the earlier SAT approach, wrote Program A and witness checks, ran the original order-17 computation and drafted its argument. A separate Claude session implemented Program B without seeing Program A. Another reviewed Program A and the proof. Claude also initiated an order-18 run of Program B. |
| OpenAI Codex | Developed the Lean formalization of the reduction and audit tooling, reran the order-17 exclusions and assembled the archived examples. At order 18, Codex ran and cross-checked the two implementations, checked the witness files, set up the additional proof audit, and prepared the data, verification scripts and documentation. [Audit status](STATUS18.md) records the extent of completed checks. |

The two implementations use different encodings and solvers. They share the mathematical problem and parts of the reduction. Agreement tests the implementation choices. It cannot rule out every shared mathematical assumption. The Lean files, [order-17 audit](AUDIT.md) and [order-18 note](ORDER18.md) document what was checked independently.

Software used includes CaDiCaL, MiniSat, Glucose for earlier cross-checks, idrup-check, NetworkX, Lean and Mathlib. The original source, licence and project references remain in their respective files.

# Auditing the cycle-set count at order 17

Juan Rusakiewicz Serna

For the subsequent calculation see the [order-18 note](ORDER18.md) and its [verification status](STATUS18.md).

This supplement to [the proof](proof.md) separates three questions. Does the
encoding retain a witness of every feasible spectrum? Does the implementation
write the intended formula? Are the solver's negative answers justified?
Different checks address each question.

## 1. The mathematical reduction

The [Lean 4.34.1 project](lean) works with `SimpleGraph (Fin n)`. A length
is an integer at least three. A cycle is an injective list with consecutive
adjacencies, including the last-to-first adjacency. Extra edges between
vertices on the list are allowed. The following map also gives a short
reading order.

| File | Main results |
| --- | --- |
| [Defs](lean/Erdos84/Defs.lean) | `forced_length` makes an edge compulsory for a length. `edge_coverage` works for every selection of representatives. |
| [Relabel](lean/Erdos84/Relabel.lean) | `spectrum_map` handles isolated vertices. `exists_pinned` and `exists_oriented` handle labels, starting points and directions. |
| [Normal](lean/Erdos84/Normal.lean) | `normal_form` makes the choices simultaneously. `Normal.lex` applies to every permutation preserving the unordered edges of the distinguished cycle. The rotation and reflection lemmas check both generators' forms. |
| [Extras](lean/Erdos84/Extras.lean) | `Normal.column_order` and `Normal.support_prefix` give both restrictions on extra vertices, even for nonconsecutive labels. |
| [Encoding](lean/Erdos84/Encoding.lean) | `encode`, `decode`, `encoding_iff` justify the named constraints and all valid cuts in both directions. |
| [Certificates](lean/Erdos84/Certificates.lean) | `prefix_guards` covers comparisons with fixed coordinates skipped. `distinct_models` bounds model-producing rounds. `exact_family` reduces a count to witnesses and refutations at the final order. |

Here is the symmetry point most sensitive to the ordering of variables.
Choose a graph maximal in the row-major order of **upper-triangular**
entries among all pinned edge-minimal witnesses. Constant zero padding
on and below the diagonal has no effect. Interchanging two extra vertices
$a<b$ respects the pin. At a first disagreement on the distinguished
vertices, the value at $(i,a)$ must be one. Otherwise the interchange
improves the word. If $a$ were isolated and $b$ used, every edge lost
by the interchange would have an earlier image gained by it. Thus the
leading difference could not be a loss. The second assertion still works
when neither vertex touches the distinguished cycle.

In the formal statement the adjacency relation supplies the edge
variables. `Assignment` supplies the other predicates. `Cuts` quantifies
over **all** forbidden cycles. A satisfying assignment for all such
clauses also satisfies any subset of them, including the eagerly added
short cycles. Hence a contradiction using just a subset suffices. In the
opposite direction one must check a witness for *all* forbidden lengths.

For a local check, install the pinned toolchain and retrieve the Mathlib
cache if needed.

```bash
(cd lean && lake exe cache get)
bash verify.sh
# Optionally replay imported dependencies as well
bash verify.sh --fresh
```

[Check.lean](lean/Check.lean) prints the statements and axiom lists.
The script allows only `propext`, `Classical.choice` and `Quot.sound`.
The formalisation proves the semantic reduction for general orders.
The C++ programs, numeric variable allocation, IDRUP checker, graph
files and the numerical equality $f(17)=11273$ remain outside Lean.

## 2. All negative decisions

Of the $2^{15}=32768$ masks, 11,273 have witnesses and 21,495 were rejected.
After the original computation, each rejection was recomputed using the
instrumented Program A, with an incremental proof. For each mask,
`idrup-check` accepted the transcript and proof, and a separate pass checked
every lazy clause for a single cycle of forbidden length. This involved
636,874 satisfiable rounds, 21,495 final unsatisfiable queries, and
140,992,030 lazy clauses.

[checked17.tsv](data/checked17.tsv) records the mask, checker outcome,
number of satisfiable rounds and number of lazy clauses. The last two
columns agree with the original Program A statistics for every rejection.
`python3 -I code/audit_sample.py` compares the candidate lists, both
programs' decisions, the complement of both witness families, and the
check records. The table is a log. The [full replay commands](ORDER18.md#4-reproducing)
regenerate and check the proofs, deleting each temporary pair after use.

## 3. Six downloadable ICNF/IDRUP proof pairs

The [audit-17 release](https://github.com/jrusakie/erdos84-cycle-sets/releases/tag/audit-17)
contains twelve compressed files. They allow a check without CaDiCaL or a
repeat of the entire search. Select one negative mask in each nonempty
stratum defined by the presence of length 17 and the number of satisfiable
rounds (up to 20, 21–200, above 200). Within a stratum minimise the SHA-256
digest of the ASCII string `erdos-84/sample/17/` followed by the decimal
mask. The rule uses the original statistics. The sample illustrates the
procedure and gives reproducible individual certificates.

| Mask | 17 present | Static clauses | Queries including final UNSAT | Cuts |
| ---: | :---: | ---: | ---: | ---: |
| 85504 | no | 83,846 | 13 | 294 |
| 117000 | no | 93,628 | 41 | 3,672 |
| 9528 | no | 52,127 | 274 | 17,697 |
| 205704 | yes | 101,344 | 13 | 3,965 |
| 202248 | yes | 92,906 | 23 | 5,001 |
| 257872 | yes | 167,915 | 228 | 23,659 |

With Python 3.10+ and its standard library, Git, a C compiler and GitHub CLI,
run from the repository root. Downloading the files by hand to `cert/`
works as well.

```bash
git clone https://github.com/arminbiere/idrup-check.git tools/idrup-check
(cd tools/idrup-check && git checkout 14ef226689dce88a40ddc7471713687007d44337 && ./configure && make idrup-check)
gh release download audit-17 --repo jrusakie/erdos84-cycle-sets --pattern '*.xz' --dir cert
python3 -I code/test_audit.py
python3 -I code/audit_sample.py --assets cert --checker tools/idrup-check/idrup-check
```

The [driver](code/audit_sample.py) verifies the sample selection and the
[compressed digests](data/samples17.sha256). It unpacks one pair at a time.
An [independent Python specification](code/audit_icnf.py) regenerates every
static clause in transcript order and checks the query protocol. Each new
clause must consist of distinct negative edge literals forming a single
cycle of forbidden length present in the displayed model. A final query with
empty assumptions must end in UNSAT with empty core. The independent
[IDRUP checker](https://github.com/arminbiere/idrup-check/tree/14ef226689dce88a40ddc7471713687007d44337)
then checks the incremental proof. The static clause comparison and
model-membership check apply to these six files. The full run in §2 used
the original [cycle checker](code/check_cuts.py).

## Provenance

The underlying calculation and its review were carried out with Claude
(Anthropic). OpenAI Codex (GPT-6) produced the Lean development, reran the
negative cases, and prepared the sample, independent transcript audit,
tests and this supplement. See [the original proof](proof.md) for prior
work by Manyama, Boutarin and Dunås, including Manyama's earlier formal
edge lemma. This material has not received independent human peer review.

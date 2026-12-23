# Reproducing the cycle-set count at order 18

**Juan Rusakiewicz Serna** · [Computation and data](README.md) · [Proof audit status](STATUS18.md) · [Contributions](CONTRIBUTIONS.md)

## 1. What is counted

Encode a cycle-length set by setting bit $L$ when a simple cycle of length $L$ is present. For $n=18$, the 16 lengths from 3 through 18 give 65,536 masks, including zero. The [order-17 family](data/R17_programA.txt) contributes 11,273 masks by adding an isolated vertex. The remaining 54,263 masks are precisely the new decision problems. The argument in the [original proof](proof.md) applies with $n=18$.

| Decision on a new mask | A · CaDiCaL | B · MiniSat |
|---|---:|---:|
| Realized by gluing smaller witnesses before SAT | 0 | 471 |
| Realized by the main search | 10,069 | 9,598 |
| Excluded | 44,194 | 44,194 |
| Total | 54,263 | 54,263 |

Both procedures give the same 21,342 masks. Thus 11,273 + 10,069 = 21,342 and 21,342 + 44,194 = 65,536. Of the 10,069 new masks, 5,731 contain length 18. The other 4,338 cannot be obtained by restricting attention to Hamiltonian graphs.

## 2. Compare the data

Run the commands below from the repository root with Python 3.10 or later. Each line in a family file starts with the mask. A stores the witness order next, followed by edges. B stores the edges immediately after the mask. The conversion supplies 18 as an upper bound and allows isolated vertices.

```bash
(cd data && shasum -a 256 -c SHA256SUMS)
python3 -I code/compare_families.py data/R18_programA.txt data/R18_programB.txt
python3 -I code/family_stats.py data/R17_programA.txt data/R18_programA.txt
python3 -I code/audit_sample.py
python3 -I code/audit18.py
```

With NetworkX 3.x, the following commands check both sets of witness graphs. A second routine enumerates cycles by depth-first search. The verifier uses Python assertions, so run without optimization.

```bash
python3 -I code/verify_witnesses.py data/R18_programA.txt 18
bfile=$(mktemp)
awk '{ $1 = $1 " 18"; print }' data/R18_programB.txt > "$bfile"
python3 -I code/verify_witnesses.py "$bfile" 18
rm "$bfile"
```

The [A decision log](data/stats18_programA.txt) records the mask, decision, round count, cut count and CPU time. The [B log](data/log18_programB.tsv) distinguishes UNION, SAT and UNSAT. The comparison checks the candidate list against the complement of the prior family and checks agreement mask by mask. A match between two totals alone would be insufficient.

## 3. Check the exclusions

Program A recorded 1,698,628 search rounds and 411,041,195 forbidden-cycle cuts for the negative cases. These totals describe the search. The [completed audit](STATUS18.md) covers all 44,194 exclusions. The workflow and `verify.sh` require a matching record for every exclusion.

The three [stored proof pairs](data/proofs18) were retained during the run. They are convenience examples, chosen from active workers. They support inspection of the static encoding, the protocol, the added cycle clauses and the proof replay. No statistical inference is made from the examples.

| Mask | Static clauses | Queries | Cuts |
|---:|---:|---:|---:|
| 475576 | 136,399 | 30 | 16,857 |
| 475584 | 137,137 | 13 | 2,208 |
| 475592 | 140,968 | 17 | 6,241 |

To replay the examples locally with the pinned checker, start with an empty `tools/idrup-check` destination.

```bash
mkdir -p tools
git clone https://github.com/arminbiere/idrup-check.git tools/idrup-check
(cd tools/idrup-check && git checkout 14ef226689dce88a40ddc7471713687007d44337 && ./configure && make idrup-check)
python3 -I code/audit18.py --checker tools/idrup-check/idrup-check
```

The option `--checker` replays all three stored pairs. Checking records does not replay the remaining proofs. The following section gives the full recomputation procedure.

## 4. Reproducing

Use fresh output directories. Program A needs a C++17 compiler and CaDiCaL 3.1.1.

```bash
mkdir -p tools
git clone https://github.com/arminbiere/cadical.git tools/cadical
(cd tools/cadical && git checkout 601d873c26b9061c6f35a5a39d59a18ed175010e && ./configure && make)
c++ -O2 -std=c++17 -I tools/cadical/src -o code/cyclesat code/cyclesat.cpp \
    tools/cadical/build/libcadical.a -lpthread
mkdir out
cp data/R17_programA.txt out/R17.txt
./code/cyclesat 18 18 3 out
python3 -I code/compare_families.py out/R18.txt data/R18_programA.txt
```

To reconstruct both orders from the published order-16 family, use a fresh directory, copy `data/R16_programA.txt` as `R16.txt` and run `./code/cyclesat 17 18 3 out`. Program B uses the separate [build and run instructions](programB/README.md). After producing orders 0 through 17, run the following command inside `programB`.

```bash
./rn --from 18 --to 18 --dir runs/final --progress 2000
```

For a complete proof replay from the repository root, build both tools above and use the same CaDiCaL revision. Each run generates the incremental problems and proofs, checks them and deletes the temporary pairs. Each worker can use a full CPU core.

```bash
c++ -O2 -std=c++17 -I tools/cadical/src -I code -o code/idrup_spot code/idrup_spot.cpp \
    tools/cadical/build/libcadical.a -lpthread
mkdir cert18
python3 -I code/certify_unsat.py 18 data/stats18_programA.txt cert18 cert18.log 3
```

For order 17, use `17 data/stats17_programA.txt cert17 cert17.log 3` after creating `cert17`. Reusing an existing log skips already verified masks. For a fresh audit start with an unused log path. The [order-17 supplement](AUDIT.md) describes the Lean proof and the distinction between the mathematical reduction and the emitted clauses. This calculation does not determine the asymptotic behavior of the sequence.

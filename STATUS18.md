# Order 18 · Independent proof checks

**Complete log.** All 44,194 negative decisions have matching verification records. The full audit consistency check passed.

The two decision procedures agree on all 54,263 candidates, including the 10,069 new positive cases. The negative-case audit regenerates solver proofs with Program A, checks them with an independent IDRUP checker, and verifies the cycle cuts. [The log](data/checked18.tsv) lists only completed checks. The four fields give the mask, verdict, number of rounds and number of cuts. The [manifest](data/SHA256SUMS) covers the stored data.

The full proof files are temporary. Three [example pairs](data/proofs18) are included for direct replay. Checking the log compares records with the census. Checking a proof invokes the independent verifier. See [the audit procedure](ORDER18.md).

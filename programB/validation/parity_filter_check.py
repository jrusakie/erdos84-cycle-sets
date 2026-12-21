"""Checks the parity filter against the SAT decisions of a run and measures
the solver time it would save. A filtered candidate must never be SAT.

Usage: .venv/bin/python -I validation/parity_filter_check.py RUN_DIR NMIN NMAX
"""

import sys


def parity_excluded(n, T):
    """True if the parity lemma proves that T is not realisable on n vertices.

    M = max T even. Every l-cycle with l odd needs a parity-violating
    excursion of the M-cycle as a segment (lengths p + d and p + M - d both
    odd and in T, p - 1 <= n - M internal vertices, p <= l - 1) or at most
    one vertex on the M-cycle (l - 1 <= n - M)."""
    M = max(T)
    odd = [L for L in T if L % 2]
    if M % 2 or not odd:
        return False
    k = n - M
    ps = [p for d in range(1, M) for p in range(1, k + 2)
          if (p + d) % 2 and (p + d) in T and (p + M - d) in T]
    for L in odd:
        if L - 1 > k and not any(p <= L - 1 for p in ps):
            return True
    return False


def main():
    d, nmin, nmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    bad = 0
    for n in range(nmin, nmax + 1):
        tot_cpu = filt_cpu = 0.0
        n_cand = n_filt = 0
        top = []
        with open(f"{d}/log{n}.tsv") as f:
            for line in f:
                if line.startswith("#"):
                    continue
                c = line.rstrip("\n").split("\t")
                if c[3] not in ("SAT", "UNSAT"):
                    continue
                T = {L for L in range(32) if int(c[1]) >> L & 1}
                cpu = float(c[9])
                tot_cpu += cpu
                n_cand += 1
                if parity_excluded(n, T):
                    n_filt += 1
                    filt_cpu += cpu
                    top.append((cpu, c[2]))
                    if c[3] == "SAT":
                        bad += 1
                        print(f"  ERROR: filter excludes realisable {c[2]} at n={n}")
        top.sort(reverse=True)
        print(f"n={n}: {n_filt}/{n_cand} candidates filtered, "
              f"cpu {filt_cpu:.1f}/{tot_cpu:.1f} s; slowest filtered: "
              + ", ".join(f"{s} {t:.2f}s" for t, s in top[:4]))
    print("FILTER CONSISTENT" if not bad else f"FILTER WRONG ({bad})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

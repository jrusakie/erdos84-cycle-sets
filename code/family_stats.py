#!/usr/bin/env python3
"""Summary statistics of the families R(n) written by the programs.

Usage: python3 -I code/family_stats.py R_FILE_n-1 R_FILE_n [more consecutive files ...]

Each file has one line per realizable set: "mask order edges..." (bit L of mask = length L).
For consecutive files R(n-1), R(n) it prints f(n) = |R(n)|, f(n)/2^(n/2),
h(n) = number of new sets that contain n, and g(n) = number of new sets that do not contain n
(they need exactly n vertices), and checks R(n-1) ⊆ R(n).
"""
import sys


def masks(path):
    out = set()
    with open(path) as fh:
        for line in fh:
            if line.strip():
                out.add(int(line.split()[0]))
    return out


def main(paths):
    fams = [masks(p) for p in paths]
    for prev, cur in zip(fams, fams[1:]):
        n = max(m.bit_length() - 1 for m in cur if m)
        if not prev <= cur:
            print(f"n={n}: R(n-1) is NOT contained in R(n)")
            sys.exit(1)
        new = cur - prev
        h = sum(1 for m in new if (m >> n) & 1)
        g = len(new) - h
        print(f"n={n} f(n)={len(cur)} f(n)/2^(n/2)={len(cur) / 2 ** (n / 2):.2f} "
              f"new={len(new)} h(n)={h} g(n)={g}")


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    main(sys.argv[1:])

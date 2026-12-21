"""Compares the families of two runs: the masks of DIR1/R<n>.txt and
DIR2/R<n>.txt must be identical for every n in NMIN..NMAX.

Usage: .venv/bin/python -I compare_runs.py DIR1 DIR2 NMIN NMAX
"""

import sys


def masks(path):
    with open(path) as f:
        return {int(line.split()[0]) for line in f if line.strip()}


def main():
    d1, d2, nmin, nmax = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    ok = True
    for n in range(nmin, nmax + 1):
        a, b = masks(f"{d1}/R{n}.txt"), masks(f"{d2}/R{n}.txt")
        same = a == b
        ok &= same
        extra = "" if same else f" only first: {sorted(a - b)[:10]} only second: {sorted(b - a)[:10]}"
        print(f"n={n}: {len(a)} vs {len(b)} {'identical' if same else 'DIFFERENT'}{extra}")
    print("COMPARE OK" if ok else "COMPARE FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

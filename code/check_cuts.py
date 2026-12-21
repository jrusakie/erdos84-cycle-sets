#!/usr/bin/env python3
"""Check the lazy cuts in an incremental CNF written by code/idrup_spot.cpp.

Usage: python3 -I check_cuts.py N FILE.icnf [FILE.icnf ...]   (the file name is <mask>.icnf)

The encoder of code/cyclesat.cpp creates the edge variables first, in row-major order of the
pairs (0,1), (0,2), ..., (n-2,n-1), so variable k (1-based) is the k-th pair. Every clause
added after the first solver call ('q' line) must be a cut: all literals negative, all
variables edge variables, and the edges must form one cycle whose length is not in the set T
encoded by the mask (bit L = length L). Such a clause is satisfied by every graph whose cycle
set is T, which is what makes the cuts sound. Prints one line per file and exits non-zero on
any failure.
"""
import os
import sys


def pairs(n):
    return [(u, v) for u in range(n) for v in range(u + 1, n)]


def is_single_cycle(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    if len(edges) < 3 or any(len(nb) != 2 for nb in adj.values()):
        return False
    # connected?
    start = next(iter(adj))
    seen, stack = {start}, [start]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(adj) == len(edges)


def check(n, path):
    mask = int(os.path.basename(path).split(".")[0])
    pr = pairs(n)
    after_query = False
    cuts = 0
    queries = 0
    with open(path) as fh:
        for line in fh:
            if line.startswith("q"):
                after_query = True
                queries += 1
                continue
            if not line.startswith("i") or not after_query:
                continue
            lits = [int(x) for x in line.split()[1:]]
            assert lits[-1] == 0
            lits = lits[:-1]
            if not lits or any(l >= 0 or -l > len(pr) for l in lits):
                return False, f"cut is not a negative clause over edge variables: {line.strip()}"
            edges = [pr[-l - 1] for l in lits]
            if not is_single_cycle(edges):
                return False, f"cut is not a cycle: {line.strip()}"
            if (mask >> len(edges)) & 1:
                return False, f"cut excludes a cycle of allowed length {len(edges)}"
            cuts += 1
    return True, f"{queries} queries, {cuts} cuts, all are cycles of forbidden lengths"


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    n = int(sys.argv[1])
    bad = 0
    for path in sys.argv[2:]:
        ok, msg = check(n, path)
        print(f"{os.path.basename(path)}: {'OK' if ok else 'FAIL'}: {msg}")
        bad += not ok
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

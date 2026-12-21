"""Independent check of R<n>.txt files with networkx (no code shared with rn).

For every line "mask u-v u-v ..." of R<n>.txt it rebuilds the graph, checks
that it is simple with all vertices in 0..n-1, computes the set of lengths of
its simple cycles with networkx.simple_cycles and compares it with the mask.
It also checks that masks are distinct and use only bits 3..n, that
R(n-1) is contained in R(n), and compares |R(n)| with OEIS A399654.

Usage: .venv/bin/python -I verify_nx.py DIR NMIN NMAX
"""

import sys
import time

import networkx as nx

A399654 = [1, 1, 1, 2, 4, 6, 11, 21, 40, 75, 133, 247, 467, 878, 1644, 3152, 5947]


def read_family(path, n):
    fam = {}
    with open(path) as f:
        for lineno, line in enumerate(f, 1):
            parts = line.split()
            if not parts:
                continue
            mask = int(parts[0])
            if mask in fam:
                raise ValueError(f"{path}:{lineno}: repeated mask {mask}")
            if mask & 0b111 or mask >> (n + 1):
                raise ValueError(f"{path}:{lineno}: mask {mask} uses lengths outside 3..{n}")
            edges = []
            for tok in parts[1:]:
                u, v = tok.split("-")
                edges.append((int(u), int(v)))
            fam[mask] = edges
    return fam


def lengths_of(n, edges):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError(f"bad edge {u}-{v}")
        if g.has_edge(u, v):
            raise ValueError(f"repeated edge {u}-{v}")
        g.add_edge(u, v)
    mask = 0
    for cyc in nx.simple_cycles(g):
        mask |= 1 << len(cyc)
    return mask


def main():
    d, nmin, nmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    prev = None
    ok = True
    for n in range(nmin, nmax + 1):
        t0 = time.time()
        fam = read_family(f"{d}/R{n}.txt", n)
        bad = [m for m, e in fam.items() if lengths_of(n, e) != m]
        status = "all witnesses verified" if not bad else f"{len(bad)} WRONG witnesses"
        if bad:
            ok = False
        if prev is not None and not set(prev) <= set(fam):
            status += "; R(n-1) NOT contained in R(n)"
            ok = False
        oeis = A399654[n] if n < len(A399654) else None
        if oeis is not None and oeis != len(fam):
            ok = False
        print(f"n={n}: |R(n)|={len(fam)} OEIS={oeis} {status} ({time.time() - t0:.1f}s)",
              flush=True)
        prev = fam
    print("VERIFY OK" if ok else "VERIFY FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

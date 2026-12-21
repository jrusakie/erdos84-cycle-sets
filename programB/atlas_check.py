"""R(n) for n <= 7 from the networkx graph atlas (all 1253 graphs with at most
7 vertices up to isomorphism), compared with the masks of DIR/R<n>.txt.

Usage: .venv/bin/python -I atlas_check.py DIR
"""

import sys

import networkx as nx


def main():
    d = sys.argv[1]
    by_order = {n: set() for n in range(8)}
    for g in nx.graph_atlas_g():
        mask = 0
        for cyc in nx.simple_cycles(g):
            mask |= 1 << len(cyc)
        by_order[g.number_of_nodes()].add(mask)
    ok = True
    acc = set()
    for n in range(8):
        acc |= by_order[n]
        with open(f"{d}/R{n}.txt") as f:
            fam = {int(line.split()[0]) for line in f if line.strip()}
        same = fam == acc
        ok &= same
        print(f"n={n}: atlas gives {len(acc)} sets, R{n}.txt has {len(fam)}: "
              f"{'identical' if same else 'DIFFERENT'}")
    print("ATLAS OK" if ok else "ATLAS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

"""Check every witness in an R<n>.txt file produced by cyclesat (or a compatible program).

Each line: <mask> <order> <u-v> <u-v> ...   (bit L of mask set iff length L is in the set)
For every line we check, with two independent routines (networkx.simple_cycles and an
explicit depth-first enumeration written here), that the witness graph has at most n
vertices and that its cycle set is exactly the set encoded by the mask.  We also check that
all masks are distinct and only use lengths 3..n.

Usage: python -I verify_witnesses.py R17.txt 17
"""
import sys
import networkx as nx


def spectrum_networkx(edges):
    G = nx.Graph()
    G.add_edges_from(edges)
    mask = 0
    for c in nx.simple_cycles(G):
        if len(c) >= 3:
            mask |= 1 << len(c)
    return mask


def spectrum_dfs(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    verts = sorted(adj)
    mask = 0
    for s in verts:
        # simple paths starting at s through vertices larger than s
        stack = [(s, 1, frozenset([s]))]
        while stack:
            v, length, used = stack.pop()
            for w in adj[v]:
                if w == s and length >= 3:
                    mask |= 1 << length
                elif w > s and w not in used:
                    stack.append((w, length + 1, used | {w}))
    return mask


def main():
    path, n = sys.argv[1], int(sys.argv[2])
    seen = set()
    count = 0
    for line in open(path):
        parts = line.split()
        if not parts:
            continue
        mask = int(parts[0])
        edges = [tuple(map(int, p.split('-'))) for p in parts[2:]]
        assert mask not in seen, 'duplicate set %d' % mask
        seen.add(mask)
        assert mask & 0b111 == 0 and mask < (1 << (n + 1)), 'bad lengths in %d' % mask
        verts = {v for e in edges for v in e}
        assert len(verts) <= n, 'witness of %d has %d vertices' % (mask, len(verts))
        assert all(u != v for u, v in edges), 'loop in witness of %d' % mask
        assert len(set(frozenset(e) for e in edges)) == len(edges), 'multi-edge in witness of %d' % mask
        s1 = spectrum_networkx(edges)
        s2 = spectrum_dfs(edges)
        assert s1 == mask, 'networkx disagrees for %d: %d' % (mask, s1)
        assert s2 == mask, 'dfs disagrees for %d: %d' % (mask, s2)
        count += 1
    print('%s: %d sets, all witnesses verified twice (networkx and DFS), max order %d' % (path, count, n))


if __name__ == '__main__':
    main()

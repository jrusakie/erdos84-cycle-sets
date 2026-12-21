"""Compare two families of cycle sets.

Accepted formats (detected per file):
  * cyclesat / programB:  "<mask> ..."  (first token is the bitmask, bit L = length L)
  * OEIS b-file style witness list of A399654 (Boutarin):  "3 4 5 | 0-1 0-2 ..."
Optionally restrict both families to sets realisable with at most n vertices when the
second format carries witnesses (the number of witness vertices is used as the order).

Usage: python -I compare_families.py FILE_A FILE_B [n]
"""
import sys


def load(path, nmax=None):
    fam = set()
    for line in open(path):
        if not line.strip():
            continue
        if '|' in line:
            lengths, edges = line.split('|')
            mask = sum(1 << int(x) for x in lengths.split())
            verts = {int(v) for e in edges.split() for v in e.split('-')}
            if nmax is not None and len(verts) > nmax:
                continue
            fam.add(mask)
        else:
            fam.add(int(line.split()[0]))
    return fam


def show(mask):
    return '{' + ','.join(str(L) for L in range(3, 32) if (mask >> L) & 1) + '}'


def main():
    a, b = sys.argv[1], sys.argv[2]
    n = int(sys.argv[3]) if len(sys.argv) > 3 else None
    A, B = load(a, n), load(b, n)
    print('%s: %d sets; %s: %d sets' % (a, len(A), b, len(B)))
    onlyA, onlyB = sorted(A - B), sorted(B - A)
    print('only in first: %d %s' % (len(onlyA), [show(m) for m in onlyA[:20]]))
    print('only in second: %d %s' % (len(onlyB), [show(m) for m in onlyB[:20]]))
    print('IDENTICAL' if not onlyA and not onlyB else 'DIFFERENT')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Read one Program A ICNF transcript without importing the encoder.

The independent specification below emits clauses in canonical transcript
order. It compares all clauses before the first query. Afterwards it checks
that each new clause is a valid forbidden-cycle cut. An IDRUP checker is
still required for the satisfiability answers and the final contradiction.
"""

import argparse
from itertools import combinations, count, permutations
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def edge_order(n):
    return tuple(combinations(range(n), 2))


def clauses(n, mask):
    """The static formula, including the default eager lengths 3 and 4."""
    lengths = [m for m in range(3, n+1) if mask & (1 << m)]
    require(len(lengths) >= 2 and sum(1 << m for m in lengths) == mask,
            "the mask should contain at least two valid lengths")
    longest = lengths[-1]
    vertices = range(n)
    pairs = edge_order(n)
    variable = count(1).__next__
    edge = {pair: variable() for pair in pairs}

    def x(i, j):
        return edge[min(i, j), max(i, j)]

    outer = [x(i, (i+1) % longest) for i in range(longest)]
    for e in outer:
        yield (e,)

    coverage = {e: [] for e in edge.values() if e not in outer}

    def distinct(row):
        for a, b in combinations(row, 2):
            yield (-a, -b)

    for size in lengths[:-1]:
        position = [tuple(variable() for _ in vertices) for _ in range(size)]
        for row in position:
            yield row
            yield from distinct(row)
        for column in zip(*position):
            yield from distinct(column)

        for left, right in zip(position, position[1:]+position[:1]):
            for a, b in permutations(vertices, 2):
                use = variable()
                e = x(a, b)
                yield (-use, left[a])
                yield (-use, right[b])
                yield (use, -left[a], -right[b])
                yield (-use, e)
                if e in coverage:
                    coverage[e].append(use)

        for v in vertices:
            for u in range(v):
                for row in position[1:]:
                    yield (-position[0][v], -row[u])
                yield (-position[1][v], -position[-1][u])

    for e, uses in coverage.items():
        yield (-e, *uses)

    used = []
    for j in range(longest, n):
        marker = variable()
        used.append(marker)
        incident = [x(j, i) for i in vertices if i != j]
        for e in incident:
            yield (-e, marker)
        yield (-marker, *incident)
    for left, right in zip(used, used[1:]):
        yield (-right, left)

    def lex_leader(comparisons, full):
        # The auxiliary is forced true for an equal prefix. For extra
        # vertices it is also forced false after the first difference.
        prefix = None
        for index, (a, b) in enumerate(comparisons):
            guard = () if prefix is None else (-prefix,)
            yield (*guard, a, -b)
            if index+1 == len(comparisons):
                break
            same = variable()
            if full:
                if prefix is not None:
                    yield (-same, prefix)
                yield (-same, a, -b)
                yield (-same, -a, b)
                yield (same, *guard, a, b)
                yield (same, *guard, -a, -b)
            else:
                yield (*guard, -a, -b, same)
                yield (*guard, a, b, same)
            prefix = same

    for j in range(longest, n-1):
        col = [(x(i, j), x(i, j+1)) for i in range(longest)]
        yield from lex_leader(col, True)
    for sign in (1, -1):
        for rotation in range(longest):
            if sign == 1 and rotation == 0:
                continue
            perm = [(rotation+sign*i) % longest if i < longest else i for i in vertices]
            col = [(edge[i, j], x(perm[i], perm[j])) for i, j in pairs]
            yield from lex_leader([(a, b) for a, b in col if a != b], False)

    if 3 not in lengths:
        for i, j, k in combinations(vertices, 3):
            yield (-x(i, j), -x(j, k), -x(i, k))
    if 4 not in lengths:
        for i, j, k, l in combinations(vertices, 4):
            for a, b, c in ((j, k, l), (j, l, k), (k, j, l)):
                yield (-x(i, a), -x(a, b), -x(b, c), -x(c, i))


def check_cut(literals, pairs, mask, line_no):
    def valid(test):
        require(test, f"invalid forbidden-cycle cut on line {line_no}")

    size = len(literals)
    valid(size >= 3 and not (mask & (1 << size)))
    valid(len(set(literals)) == size)
    valid(all(-len(pairs) <= e < 0 for e in literals))
    adjacency = {}
    for literal in literals:
        a, b = pairs[-literal-1]
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)
    valid(all(len(v) == 2 for v in adjacency.values()))
    # Follow the walk until it returns, rejecting disjoint cycle unions.
    start = min(adjacency)
    before, current = start, min(adjacency[start])
    walked = 1
    while current != start:
        other, = adjacency[current] - {before}
        before, current = current, other
        walked += 1
        valid(walked <= size)
    valid(walked == size)


def parse_record(line, letter, line_no):
    words = line.split()
    require(len(words) >= 2 and words[0] == letter and words[-1] == "0",
            f"malformed {letter} record on line {line_no}")
    literals = tuple(map(int, words[1:-1]))
    require(0 not in literals, f"embedded zero on line {line_no}")
    return literals


def inspect(stream, n, mask):
    """Return counts of static clauses, solver queries and lazy clauses."""
    require(stream.readline().strip() == "p icnf", "missing ICNF header")
    pairs = edge_order(n)
    static = 0
    for clause in clauses(n, mask):
        static += 1
        have = parse_record(stream.readline(), "i", static+1)
        require(have == clause, f"static clause {static} differs from the specification")

    state = "query"
    queries = cuts = since = 0
    for line_no, raw in enumerate(stream, start=static+2):
        line = raw.strip()
        if state == "cuts" and line.startswith("i "):
            cut = parse_record(line, "i", line_no)
            check_cut(cut, pairs, mask, line_no)
            require(all(-lit in present for lit in cut),
                    f"the cut on line {line_no} does not exclude the displayed model")
            since += 1
            cuts += 1
        elif state in ("query", "cuts") and line == "q 0":
            require(state == "query" or since > 0, "missing cut between queries")
            queries += 1
            since = 0
            state = "answer"
        elif state == "answer" and line == "s SATISFIABLE":
            state = "edges"
        elif state == "edges":
            model = parse_record(line, "v", line_no)
            require(tuple(map(abs, model)) == tuple(range(1, len(pairs)+1)),
                    f"wrong edge assignment on line {line_no}")
            present = {e for e in model if e > 0}
            state = "cuts"
        elif state == "answer" and line == "s UNSATISFIABLE":
            state = "core"
        elif state == "core" and line == "u 0":
            state = "end"
        else:
            raise ValueError(f"unexpected record on line {line_no} in state {state}")
    require(state == "end", "missing unconditional final UNSAT query")
    return static, queries, cuts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("mask", type=int)
    parser.add_argument("file", type=Path)
    options = parser.parse_args()
    with options.file.open(encoding="ascii") as source:
        counts = inspect(source, options.n, options.mask)
    print("static %d queries %d cuts %d" % counts)

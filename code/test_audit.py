#!/usr/bin/env python3
"""Small corruption tests for the ICNF audit. No SAT solver is invoked."""

import io
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_icnf as audit  # noqa: E402


class TranscriptTests(unittest.TestCase):
    # This artificial stream is used only to test structure. Its SAT
    # responses have no proof and are never interpreted as a certificate.
    n = 5
    mask = (1 << 4) + (1 << 5)
    clause = "i -1 -2 -5 0\n"
    end = "q 0\ns UNSATISFIABLE\nu 0\n"

    def setUp(self):
        static = list(audit.clauses(self.n, self.mask))
        self.count = len(static)
        self.stream = ("p icnf\n" +
                       "".join("i " + " ".join(map(str, row)) + " 0\n" for row in static) +
                       "q 0\ns SATISFIABLE\nv 1 2 3 4 5 6 7 8 9 10 0\n" +
                       self.clause + self.end)

    def inspect(self, data):
        return audit.inspect(io.StringIO(data), self.n, self.mask)

    def test_structure(self):
        self.assertEqual(self.inspect(self.stream), (self.count, 2, 1))

    def test_modified_edge(self):
        self.assertRaisesRegex(ValueError, "static clause 1", self.inspect,
                               self.stream.replace("i 1 0\n", "i -1 0\n", 1))

    def test_bad_mask(self):
        for mask in (0, 1 << 4, self.mask + 1, self.mask + (1 << 6)):
            with self.subTest(mask=mask):
                self.assertRaises(ValueError, list, audit.clauses(self.n, mask))

    def test_corrupt_cuts(self):
        for bad in ("1 -2 -5", "-1 -2 -11", "-1 -2 -1", "-1 -2 -3",
                    "-1 -5 -8 -3", "-1 -2 0 -5", "-1 -5", ""):
            with self.subTest(cut=bad):
                self.assertRaises(ValueError, self.inspect,
                                  self.stream.replace(self.clause, "i " + bad + " 0\n"))

    def test_disconnected_cycles(self):
        # Two disjoint triangles. Every non-isolated vertex has degree two.
        pairs = audit.edge_order(6)
        ids = {e: -i for i, e in enumerate(pairs, 1)}
        cut = [ids[e] for e in ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5))]
        self.assertRaises(ValueError, audit.check_cut, cut, pairs, self.mask, 1)

    def test_cut_absent_from_model(self):
        self.assertRaisesRegex(ValueError, "displayed model", self.inspect,
                               self.stream.replace("v 1 2", "v -1 2"))

    def test_query_protocol(self):
        for bad in (self.stream[:-4], self.stream+self.end, self.stream.replace("q 0", "q 1 0"),
                    self.stream.replace("v 1 2", "v 2 2"), self.stream.replace(self.clause, ""),
                    self.stream.replace("u 0", "u 1 0"), self.stream.replace("p icnf", "p cnf")):
            with self.subTest(end=bad[-75:]):
                self.assertRaises(ValueError, self.inspect, bad)


if __name__ == "__main__":
    unittest.main()

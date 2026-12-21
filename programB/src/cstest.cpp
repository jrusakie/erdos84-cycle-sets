// Self-test of the cycle routines: known graphs, and routine A (subset DP)
// against routine B (DFS) on random graphs; also checks that every cycle
// reconstructed by CycleTable is a genuine cycle on the requested subset.
#include <cstdio>
#include <cstdlib>
#include <random>

#include "graph.hpp"

using namespace cs;

static int failures = 0;

static void expect(const char* name, const Graph& g, uint32_t want) {
  uint32_t a = cycle_lengths_dp(g), b = 0;
  bool ok = cycle_lengths_dfs(g, 1ULL << 40, &b);
  if (!ok || a != want || b != want) {
    std::printf("FAIL %s: want %s, A %s, B %s\n", name, set_to_string(want).c_str(),
                set_to_string(a).c_str(), set_to_string(b).c_str());
    failures++;
  } else {
    std::printf("ok   %-28s %s\n", name, set_to_string(want).c_str());
  }
}

static uint32_t range_mask(int lo, int hi, int step = 1) {
  uint32_t m = 0;
  for (int L = lo; L <= hi; L += step) m |= 1u << L;
  return m;
}

int main() {
  // Cycles, complete graphs, complete bipartite graphs, Petersen, wheels.
  for (int n = 3; n <= 12; n++) {
    Graph c(n);
    for (int i = 0; i < n; i++) c.add_edge(i, (i + 1) % n);
    expect(("C_" + std::to_string(n)).c_str(), c, 1u << n);
  }
  for (int n = 1; n <= 10; n++) {
    Graph k(n);
    for (int u = 0; u < n; u++)
      for (int v = u + 1; v < n; v++) k.add_edge(u, v);
    expect(("K_" + std::to_string(n)).c_str(), k, n >= 3 ? range_mask(3, n) : 0);
  }
  for (int p = 1; p <= 5; p++)
    for (int q = p; q <= 6; q++) {
      Graph b(p + q);
      for (int u = 0; u < p; u++)
        for (int v = 0; v < q; v++) b.add_edge(u, p + v);
      uint32_t want = p >= 2 ? range_mask(4, 2 * p, 2) : 0;
      expect(("K_" + std::to_string(p) + "," + std::to_string(q)).c_str(), b, want);
    }
  {
    Graph P(10);  // outer 5-cycle, inner pentagram, spokes
    for (int i = 0; i < 5; i++) {
      P.add_edge(i, (i + 1) % 5);
      P.add_edge(5 + i, 5 + (i + 2) % 5);
      P.add_edge(i, 5 + i);
    }
    expect("Petersen", P, (1u << 5) | (1u << 6) | (1u << 8) | (1u << 9));
  }
  for (int n = 4; n <= 12; n++) {  // wheel: hub n-1, rim 0..n-2
    Graph w(n);
    for (int i = 0; i < n - 1; i++) {
      w.add_edge(i, (i + 1) % (n - 1));
      w.add_edge(i, n - 1);
    }
    expect(("W_" + std::to_string(n)).c_str(), w, range_mask(3, n));
  }
  {
    Graph t(7);  // theta graph: paths of lengths 2, 3, 3 between 0 and 1
    t.add_edge(0, 2), t.add_edge(2, 1);
    t.add_edge(0, 3), t.add_edge(3, 4), t.add_edge(4, 1);
    t.add_edge(0, 5), t.add_edge(5, 6), t.add_edge(6, 1);
    // path lengths 2, 3, 3 -> cycles 5, 5, 6
    expect("theta(2,3,3)", t, (1u << 5) | (1u << 6));
  }

  // Random graphs: routine A against routine B, and table reconstruction.
  std::mt19937_64 rng(12345);
  CycleTable table;
  std::vector<std::vector<uint32_t>> forb;
  long checked = 0, cycles_checked = 0;
  for (int it = 0; it < 4000; it++) {
    int n = 3 + (int)(rng() % 12);  // 3..14
    double p = 0.05 + 0.5 * (double)(rng() % 1000) / 1000.0;
    Graph g(n);
    for (int u = 0; u < n; u++)
      for (int v = u + 1; v < n; v++)
        if ((double)(rng() % 1000000) / 1e6 < p) g.add_edge(u, v);
    uint32_t a = cycle_lengths_dp(g), b = 0;
    if (!cycle_lengths_dfs(g, 2000000000ULL, &b)) continue;  // too many cycles
    checked++;
    if (a != b) {
      std::printf("FAIL random graph n=%d: A %s B %s\n", n, set_to_string(a).c_str(),
                  set_to_string(b).c_str());
      failures++;
    }
    // reconstruct cycles of every length (treat all lengths as forbidden)
    uint32_t c = table.build(g, 0u, 50, &forb);
    if (c != a) failures++;
    for (int L = 3; L <= n; L++)
      for (uint32_t S : forb[L]) {
        std::vector<int> seq = table.cycle_on(S);
        uint32_t seen = 0;
        bool ok = (int)seq.size() == L;
        for (size_t i = 0; i < seq.size() && ok; i++) {
          int u = seq[i], v = seq[(i + 1) % seq.size()];
          ok = g.has_edge(u, v) && !((seen >> u) & 1u);
          seen |= 1u << u;
        }
        ok = ok && seen == S;
        cycles_checked++;
        if (!ok) {
          std::printf("FAIL reconstruction n=%d subset %u\n", n, S);
          failures++;
        }
      }
  }
  std::printf("random graphs compared: %ld, reconstructed cycles checked: %ld\n", checked,
              cycles_checked);
  std::printf(failures ? "SELFTEST FAILED (%d)\n" : "SELFTEST PASSED\n", failures);
  return failures ? 1 : 0;
}

// Exhaustive check for small orders, independent of the SAT pipeline and of
// graph.cpp: enumerates every labelled graph on k <= 8 vertices (Gray code
// over the edge set), keeps those of minimum degree >= 2 (a vertex of degree
// <= 1 lies on no cycle, so deleting it keeps the cycle set and the graph is
// covered by order k-1), and collects their cycle sets.
//   R_brute(k) = R_brute(k-1) u { CS(G) : |V(G)| = k, min degree >= 2 }.
// Usage: brute N [DIR]   (compares with DIR/R<k>.txt when DIR is given)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

// Cycle-length mask of a graph on n <= 8 vertices, adjacency as bytes.
// For every start s, reach[m] (m a set of vertices >= s, written relative to
// s, containing s) is the set of endpoints of paths from s with vertex set m.
static uint32_t cycle_lengths(int n, const uint8_t* adj) {
  uint32_t res = 0;
  uint8_t reach[256];
  for (int s = 0; s + 2 < n; s++) {
    const int h = n - s;
    uint8_t radj[8];
    for (int v = 0; v < h; v++) radj[v] = (uint8_t)(adj[s + v] >> s);
    std::memset(reach, 0, (size_t)1 << h);
    reach[1] = 1;
    for (int m = 1; m < (1 << h); m += 2) {
      const uint8_t e = reach[m];
      if (!e) continue;
      const int size = __builtin_popcount((unsigned)m);
      if (size >= 3 && (e & radj[0])) res |= 1u << size;
      for (int v = 0; v < h; v++) {
        if (!((e >> v) & 1)) continue;
        for (int w = 1; w < h; w++)
          if (!((m >> w) & 1) && ((radj[v] >> w) & 1)) reach[m | (1 << w)] |= (uint8_t)(1 << w);
      }
    }
  }
  return res;
}

static std::set<uint32_t> read_masks(const std::string& path, bool* ok) {
  std::set<uint32_t> s;
  std::ifstream in(path);
  *ok = (bool)in;
  std::string line;
  while (std::getline(in, line)) {
    if (line.empty()) continue;
    std::istringstream ls(line);
    unsigned long T;
    if (ls >> T) s.insert((uint32_t)T);
  }
  return s;
}

static std::string set_str(uint32_t T) {
  std::string r = "{";
  for (int L = 0; L < 32; L++)
    if ((T >> L) & 1u) r += (r.size() > 1 ? "," : "") + std::to_string(L);
  return r + "}";
}

int main(int argc, char** argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: brute N [DIR]\n");
    return 1;
  }
  const int N = std::atoi(argv[1]);
  if (N < 0 || N > 8) {
    std::fprintf(stderr, "N must be at most 8\n");
    return 1;
  }
  const std::string dir = argc > 2 ? argv[2] : "";
  std::set<uint32_t> R{0u};  // the empty set (forests)
  int bad = 0;
  for (int k = 0; k <= N; k++) {
    if (k >= 3) {
      std::vector<std::pair<int, int>> E;
      for (int u = 0; u < k; u++)
        for (int v = u + 1; v < k; v++) E.push_back({u, v});
      const int m = (int)E.size();
      uint8_t adj[8] = {0};
      int deg[8] = {0};
      // Gray code: step i flips edge ctz(i); visits all 2^m edge sets.
      const uint64_t total = 1ULL << m;
      for (uint64_t i = 1; i < total; i++) {
        const auto [u, v] = E[__builtin_ctzll(i)];
        if ((adj[u] >> v) & 1) {
          adj[u] &= (uint8_t)~(1u << v), adj[v] &= (uint8_t)~(1u << u);
          deg[u]--, deg[v]--;
        } else {
          adj[u] |= (uint8_t)(1u << v), adj[v] |= (uint8_t)(1u << u);
          deg[u]++, deg[v]++;
        }
        bool mindeg2 = true;
        for (int w = 0; w < k && mindeg2; w++) mindeg2 = deg[w] >= 2;
        if (mindeg2) R.insert(cycle_lengths(k, adj));
      }
    }
    std::printf("n=%d |R_brute(n)| = %zu", k, R.size());
    if (!dir.empty()) {
      bool ok;
      std::set<uint32_t> F = read_masks(dir + "/R" + std::to_string(k) + ".txt", &ok);
      if (!ok) {
        std::printf("  (no R%d.txt)\n", k);
        continue;
      }
      if (F == R) {
        std::printf("  identical to R%d.txt\n", k);
      } else {
        std::printf("  DIFFERS from R%d.txt (%zu sets)\n", k, F.size());
        for (uint32_t T : R)
          if (!F.count(T)) std::printf("    only brute: %s\n", set_str(T).c_str());
        for (uint32_t T : F)
          if (!R.count(T)) std::printf("    only file:  %s\n", set_str(T).c_str());
        bad++;
      }
    } else {
      std::printf("\n");
    }
    std::fflush(stdout);
  }
  return bad ? 1 : 0;
}

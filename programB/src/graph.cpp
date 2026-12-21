#include "graph.hpp"

#include <cstdio>
#include <cstdlib>
#include <sstream>

namespace cs {

int Graph::num_edges() const {
  int s = 0;
  for (int i = 0; i < n; i++) s += __builtin_popcount(adj[i]);
  return s / 2;
}

std::vector<std::pair<int, int>> Graph::edges() const {
  std::vector<std::pair<int, int>> e;
  for (int u = 0; u < n; u++)
    for (int v = u + 1; v < n; v++)
      if (has_edge(u, v)) e.push_back({u, v});
  return e;
}

std::string edges_to_string(const Graph& g) {
  std::string s;
  for (auto [u, v] : g.edges()) {
    if (!s.empty()) s += ' ';
    s += std::to_string(u) + "-" + std::to_string(v);
  }
  return s;
}

bool parse_edges(const std::string& s, int n, Graph* g) {
  *g = Graph(n);
  std::istringstream in(s);
  std::string tok;
  while (in >> tok) {
    size_t dash = tok.find('-');
    if (dash == std::string::npos || dash == 0 || dash + 1 >= tok.size()) return false;
    char* end = nullptr;
    long u = std::strtol(tok.c_str(), &end, 10);
    if (end != tok.c_str() + dash) return false;
    long v = std::strtol(tok.c_str() + dash + 1, &end, 10);
    if (*end != '\0') return false;
    if (u < 0 || v < 0 || u >= n || v >= n || u == v) return false;
    if (g->has_edge((int)u, (int)v)) return false;  // repeated edge
    g->add_edge((int)u, (int)v);
  }
  return true;
}

std::string set_to_string(uint32_t mask) {
  std::string s = "{";
  bool first = true;
  for (int L = 0; L < 32; L++)
    if ((mask >> L) & 1u) {
      if (!first) s += ',';
      s += std::to_string(L);
      first = false;
    }
  return s + "}";
}

// ---------------------------------------------------------------- routine A
uint32_t cycle_lengths_dp(const Graph& g) {
  CycleTable t;
  return t.build(g, ~0u, 0, nullptr);
}

uint32_t CycleTable::build(const Graph& g, uint32_t allowed, int cap,
                           std::vector<std::vector<uint32_t>>* forbidden) {
  g_ = g;
  const int n = g.n;
  const uint32_t N = 1u << n;
  dp_.assign(N, 0u);
  if (forbidden) forbidden->assign(n + 1, {});
  for (int s = 0; s < n; s++) dp_[1u << s] = 1u << s;
  uint32_t lengths = 0;
  // Subsets are visited in increasing numeric order; every extension
  // S -> S + {w} goes to a larger number, so dp[S] is final when visited.
  for (uint32_t S = 1; S < N; S++) {
    const uint32_t ends = dp_[S];
    if (!ends) continue;
    const int s = __builtin_ctz(S);
    const int size = __builtin_popcount(S);
    if (size >= 3 && (ends & g.adj[s])) {
      lengths |= 1u << size;
      if (forbidden && !((allowed >> size) & 1u) &&
          (int)(*forbidden)[size].size() < cap)
        (*forbidden)[size].push_back(S);
    }
    const uint32_t above = ~((2u << s) - 1u);  // vertices greater than s
    uint32_t e = ends;
    while (e) {
      const int v = __builtin_ctz(e);
      e &= e - 1;
      uint32_t ext = g.adj[v] & ~S & above;
      while (ext) {
        const int w = __builtin_ctz(ext);
        ext &= ext - 1;
        dp_[S | (1u << w)] |= 1u << w;
      }
    }
  }
  return lengths;
}

std::vector<int> CycleTable::cycle_on(uint32_t S) const {
  const int s = __builtin_ctz(S);
  uint32_t cand = dp_[S] & g_.adj[s];
  if (!cand) {
    std::fprintf(stderr, "internal error: no cycle on subset %u\n", S);
    std::abort();
  }
  int v = __builtin_ctz(cand);
  std::vector<int> seq;
  uint32_t cur = S;
  for (;;) {
    seq.push_back(v);
    if (v == s) break;
    const uint32_t prev = cur & ~(1u << v);
    const uint32_t c = dp_[prev] & g_.adj[v];
    if (!c) {
      std::fprintf(stderr, "internal error: broken path table\n");
      std::abort();
    }
    v = __builtin_ctz(c);
    cur = prev;
  }
  return seq;  // v_k, ..., s : consecutive entries adjacent, and v_k ~ s
}

// ---------------------------------------------------------------- routine B
// Written independently of routine A on purpose: adjacency lists, an explicit
// stack and a boolean "on path" array.
bool cycle_lengths_dfs(const Graph& g, uint64_t budget, uint32_t* lengths) {
  const int n = g.n;
  std::vector<std::vector<int>> nbr(n);
  for (int u = 0; u < n; u++)
    for (int v = 0; v < n; v++)
      if (u != v && g.has_edge(u, v)) nbr[u].push_back(v);
  uint32_t found = 0;
  uint64_t nodes = 0;
  std::vector<char> on_path(n, 0);
  struct Frame {
    int v;
    size_t next;  // index into nbr[v] of the next neighbour to try
  };
  std::vector<Frame> stack;
  for (int s = 0; s < n; s++) {
    // Enumerate simple paths s = p0, p1, ..., pk with all pi > s; a cycle of
    // length k+1 closes when pk ~ s and k >= 2.
    stack.clear();
    stack.push_back({s, 0});
    on_path[s] = 1;
    while (!stack.empty()) {
      Frame& f = stack.back();
      if (f.next == 0) {  // first visit of this frame
        if (++nodes > budget) {
          for (int i = 0; i < n; i++) on_path[i] = 0;
          return false;
        }
        const int depth = (int)stack.size();  // vertices on the path
        if (depth >= 3) {
          for (int w : nbr[f.v])
            if (w == s) {
              found |= 1u << depth;
              break;
            }
        }
      }
      bool pushed = false;
      while (f.next < nbr[f.v].size()) {
        const int w = nbr[f.v][f.next++];
        if (w > s && !on_path[w]) {
          on_path[w] = 1;
          stack.push_back({w, 0});
          pushed = true;
          break;
        }
      }
      if (!pushed) {
        on_path[stack.back().v] = 0;
        stack.pop_back();
      }
    }
  }
  *lengths = found;
  return true;
}

}  // namespace cs

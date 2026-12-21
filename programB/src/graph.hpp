// Small simple graphs (at most MAXN vertices) stored as adjacency bitmasks,
// plus the two independent cycle-set routines used to check every witness.
#pragma once
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace cs {

constexpr int MAXN = 24;

struct Graph {
  int n = 0;
  uint32_t adj[MAXN];
  Graph() {
    for (int i = 0; i < MAXN; i++) adj[i] = 0;
  }
  explicit Graph(int n_) : Graph() { n = n_; }
  void add_edge(int u, int v) {
    adj[u] |= 1u << v;
    adj[v] |= 1u << u;
  }
  void del_edge(int u, int v) {
    adj[u] &= ~(1u << v);
    adj[v] &= ~(1u << u);
  }
  bool has_edge(int u, int v) const { return (adj[u] >> v) & 1u; }
  int num_edges() const;
  std::vector<std::pair<int, int>> edges() const;  // u < v, sorted
};

// "u-v u-v ..." (empty string for no edges)
std::string edges_to_string(const Graph& g);
// Parses the format above; returns false on malformed input or a vertex >= n.
bool parse_edges(const std::string& s, int n, Graph* g);
// "{3,5,8}"
std::string set_to_string(uint32_t mask);

// Routine A: dynamic programme over vertex subsets. For every subset S whose
// minimum vertex is s, dp[S] is the set of vertices v such that some path
// from s to v has vertex set exactly S. A cycle with vertex set S exists iff
// |S| >= 3 and some v in dp[S] is adjacent to s. Returns the cycle-length mask
// (bit L set iff the graph has a cycle of length L). O(2^n * n^2).
uint32_t cycle_lengths_dp(const Graph& g);

// Routine B: depth-first enumeration of all simple cycles, each one started
// from its minimum vertex. Exponential in general; `budget` bounds the number
// of DFS nodes. Returns false if the budget was exhausted (result unusable).
bool cycle_lengths_dfs(const Graph& g, uint64_t budget, uint32_t* lengths);

// Same programme as routine A, but keeps the table so that one cycle on any
// subset that carries a cycle can be reconstructed. Used by the lazy loop.
class CycleTable {
 public:
  // Fills the table for g. Returns the cycle-length mask. If `forbidden` is
  // not null, (*forbidden)[L] receives up to `cap` vertex subsets carrying an
  // L-cycle, for every L whose bit is not set in `allowed`.
  uint32_t build(const Graph& g, uint32_t allowed, int cap,
                 std::vector<std::vector<uint32_t>>* forbidden);
  // One cycle (vertex sequence) whose vertex set is exactly `subset`;
  // requires that build() reported a cycle on that subset.
  std::vector<int> cycle_on(uint32_t subset) const;

 private:
  std::vector<uint32_t> dp_;
  Graph g_;
};

}  // namespace cs

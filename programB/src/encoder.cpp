#include "encoder.hpp"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>

// The same encoding is compiled against MiniSat (default, binary `rn`) or
// Glucose (-DUSE_GLUCOSE, binary `rn_glucose`); both are used through the
// common MiniSat 2.2 API (newVar, addClause_, solve, model).
#ifdef USE_GLUCOSE
#include "core/Solver.h"
namespace SATNS = Glucose;
#else
#include "minisat/core/Solver.h"
namespace SATNS = Minisat;
#endif

namespace cs {

const char* solver_name() {
#ifdef USE_GLUCOSE
  return "glucose";
#else
  return "minisat";
#endif
}

namespace {

// Three-valued literal: a MiniSat literal code (>= 0) or a constant.
using L3 = int;
constexpr L3 FALSE3 = -1;
constexpr L3 TRUE3 = -2;
inline L3 neg(L3 a) { return a == FALSE3 ? TRUE3 : (a == TRUE3 ? FALSE3 : (a ^ 1)); }
inline bool is_const(L3 a) { return a < 0; }

[[noreturn]] void fatal(const char* msg) {
  std::fprintf(stderr, "fatal: %s\n", msg);
  std::abort();
}

class Problem {
 public:
  Problem(int n, uint32_t T, const Options& o) : n_(n), T_(T), o_(o) {
    M_ = 31 - __builtin_clz(T);
    for (int L = 3; L < M_; L++)
      if (in_T(L)) req_.push_back(L);
  }
  Result run();

 private:
  struct Chosen {  // auxiliary variables of one required cycle C_L
    int L = 0;
    L3 in[MAXN];         // v lies on C_L
    L3 arc[MAXN][MAXN];  // C_L, oriented, uses the arc u -> v
    L3 root[MAXN];       // v is the minimum vertex of C_L
    std::vector<L3> rank[MAXN];  // rank[v][k], k = 1..L-1: dist(root -> v) >= k
  };

  int n_, M_;
  uint32_t T_;
  Options o_;
  std::vector<int> req_;  // T without its maximum
  SATNS::Solver S_;
  SATNS::vec<SATNS::Lit> tmp_;
  long n_clauses_ = 0;
  L3 X_[MAXN][MAXN];
  std::vector<Chosen> cyc_;
  std::set<std::vector<int>> excluded_;  // edge-id lists of excluded cycles

  bool in_T(int L) const { return L >= 0 && L < 32 && ((T_ >> L) & 1u); }
  L3 fresh() { return 2 * S_.newVar(); }
  void clause(const std::vector<L3>& c) {
    tmp_.clear();
    for (L3 l : c) {
      if (l == TRUE3) return;
      if (l == FALSE3) continue;
      tmp_.push(SATNS::toLit(l));
    }
    n_clauses_++;
    S_.addClause_(tmp_);  // an empty clause makes the solver inconsistent
  }
  bool value(L3 l) const {
    using namespace SATNS;  // l_True is a constant in MiniSat, a macro in Glucose
    if (l == TRUE3) return true;
    if (l == FALSE3) return false;
    bool pos = (S_.model[l >> 1] == l_True);
    return (l & 1) ? !pos : pos;
  }
  void at_most_one(const std::vector<L3>& v) {
    for (size_t i = 0; i < v.size(); i++)
      for (size_t j = i + 1; j < v.size(); j++) clause({neg(v[i]), neg(v[j])});
  }

  void encode_graph();
  void encode_cycle(Chosen& c, int L);
  void encode_counter(const Chosen& c);
  void encode_minimal_and_cover();
  bool parity(bool encode);
  void encode_symmetry();
  void lex_geq(const std::vector<L3>& A, const std::vector<L3>& B);
  void encode_eager_short();
  void encode_ears();
  bool exclude(const std::vector<int>& seq);  // false if already excluded
  int edge_id(int u, int v) const {
    if (u > v) std::swap(u, v);
    return u * MAXN + v;
  }
};

// ------------------------------------------------------------------ graph
void Problem::encode_graph() {
  for (int u = 0; u < n_; u++) X_[u][u] = FALSE3;
  for (int u = 0; u < n_; u++)
    for (int v = u + 1; v < n_; v++) {
      L3 x;
      if (v < M_) {  // both ends on the main cycle 0,1,...,M-1
        if (v == u + 1 || (u == 0 && v == M_ - 1)) {
          x = TRUE3;  // main-cycle edge
        } else {
          // A chord splitting the main cycle into arcs of d and M-d edges
          // closes cycles of lengths d+1 and M-d+1.
          int d = v - u;
          x = (in_T(d + 1) && in_T(M_ - d + 1)) ? fresh() : FALSE3;
        }
      } else {
        x = fresh();
      }
      X_[u][v] = X_[v][u] = x;
    }
}

// ------------------------------------------------- one required cycle C_L
void Problem::encode_cycle(Chosen& c, int L) {
  const int n = n_;
  c.L = L;
  for (int v = 0; v < n; v++) c.in[v] = fresh();
  for (int u = 0; u < n; u++)
    for (int v = 0; v < n; v++) {
      if (u == v || X_[u][v] == FALSE3) {
        c.arc[u][v] = FALSE3;
        continue;
      }
      L3 a = fresh();
      c.arc[u][v] = a;
      clause({neg(a), X_[u][v]});  // arcs are edges of the graph
      clause({neg(a), c.in[u]});
      clause({neg(a), c.in[v]});
    }
  // Every vertex of C_L has exactly one outgoing and one incoming arc.
  for (int u = 0; u < n; u++) {
    std::vector<L3> out, inc;
    for (int v = 0; v < n; v++) {
      if (c.arc[u][v] != FALSE3) out.push_back(c.arc[u][v]);
      if (c.arc[v][u] != FALSE3) inc.push_back(c.arc[v][u]);
    }
    std::vector<L3> cl = out;
    cl.push_back(neg(c.in[u]));
    clause(cl);
    cl = inc;
    cl.push_back(neg(c.in[u]));
    clause(cl);
    at_most_one(out);
    at_most_one(inc);
  }
  for (int u = 0; u < n; u++)
    for (int v = u + 1; v < n; v++) clause({neg(c.arc[u][v]), neg(c.arc[v][u])});

  // root[v] <-> in[v] and no vertex below v is on C_L. The minimum vertex of
  // an L-cycle is at most n-L.
  L3 none_below = TRUE3;
  for (int v = 0; v < n; v++) {
    c.root[v] = (v <= n - L) ? fresh() : FALSE3;
    clause({neg(c.root[v]), none_below});
    clause({neg(c.root[v]), c.in[v]});
    clause({neg(none_below), neg(c.in[v]), c.root[v]});
    L3 nb2 = fresh();
    clause({neg(nb2), none_below});
    clause({neg(nb2), neg(c.in[v])});
    clause({neg(none_below), c.in[v], nb2});
    none_below = nb2;
  }
  clause({neg(none_below)});  // C_L has at least one vertex

  // Ranks in order encoding: rank[v][k] <-> (distance from the root to v
  // along the oriented cycle) >= k, for k = 1..L-1.
  for (int v = 0; v < n; v++) {
    c.rank[v].assign(L, FALSE3);
    c.rank[v][0] = TRUE3;
    for (int k = 1; k < L; k++) c.rank[v][k] = fresh();
    for (int k = 2; k < L; k++) clause({neg(c.rank[v][k]), c.rank[v][k - 1]});
    clause({neg(c.rank[v][1]), c.in[v]});          // off-cycle vertices: rank 0
    clause({neg(c.root[v]), neg(c.rank[v][1])});   // the root has rank 0
  }
  for (int u = 0; u < n; u++)
    for (int v = 0; v < n; v++) {
      L3 a = c.arc[u][v];
      if (a == FALSE3) continue;
      const std::vector<L3>& ru = c.rank[u];
      const std::vector<L3>& rv = c.rank[v];
      // v is not the root: rank(v) = rank(u) + 1 <= L-1.
      clause({neg(a), c.root[v], rv[1]});
      for (int k = 1; k <= L - 2; k++) {
        clause({neg(a), c.root[v], neg(ru[k]), rv[k + 1]});
        clause({neg(a), c.root[v], ru[k], neg(rv[k + 1])});
      }
      clause({neg(a), c.root[v], neg(ru[L - 1])});
      // v is the root: its predecessor has rank L-1, closing exactly L vertices.
      clause({neg(a), neg(c.root[v]), ru[L - 1]});
    }

  // Orientation: the successor of the root is smaller than its predecessor.
  if (o_.orient) {
    for (int r = 0; r <= n - L; r++)
      for (int w = r + 1; w < n; w++)
        for (int u = w + 1; u < n; u++) {
          if (c.arc[r][u] == FALSE3 || c.arc[w][r] == FALSE3) continue;
          clause({neg(c.root[r]), neg(c.arc[r][u]), neg(c.arc[w][r])});
        }
  }
  if (o_.card) encode_counter(c);
}

// Redundant: exactly L vertices are on C_L (sequential counter, both
// directions). Implied by the rank constraints, added for propagation.
void Problem::encode_counter(const Chosen& c) {
  const int L = c.L;
  // cnt[j] <-> at least j of in[0..i-1], j = 0..L+1
  std::vector<L3> cnt(L + 2, FALSE3);
  cnt[0] = TRUE3;
  for (int i = 0; i < n_; i++) {
    std::vector<L3> nx(L + 2, FALSE3);
    nx[0] = TRUE3;
    for (int j = 1; j <= L + 1; j++) {
      if (cnt[j - 1] == FALSE3) {
        nx[j] = FALSE3;
        continue;
      }
      nx[j] = fresh();
      clause({neg(cnt[j]), nx[j]});
      clause({neg(cnt[j - 1]), neg(c.in[i]), nx[j]});
      clause({neg(nx[j]), cnt[j], cnt[j - 1]});
      clause({neg(nx[j]), cnt[j], c.in[i]});
    }
    cnt = nx;
  }
  clause({cnt[L]});
  clause({neg(cnt[L + 1])});
}

// ---------------------------------------- consequences of the minimality lemma
void Problem::encode_minimal_and_cover() {
  if (o_.minimal) {
    for (int u = 0; u < n_; u++)
      for (int v = u + 1; v < n_; v++) {
        if (is_const(X_[u][v])) continue;  // main-cycle edge or forbidden chord
        std::vector<L3> cl{neg(X_[u][v])};
        for (const Chosen& c : cyc_) {
          cl.push_back(c.arc[u][v]);
          cl.push_back(c.arc[v][u]);
        }
        clause(cl);
      }
  }
  if (o_.cover) {
    for (int v = M_; v < n_; v++) {
      std::vector<L3> cl;
      for (const Chosen& c : cyc_) cl.push_back(c.in[v]);
      clause(cl);
    }
  }
}

// ------------------------------------------------------------ parity lemma
// Applies when M is even. For every odd length l in T, every l-cycle Z of a
// witness (in particular the chosen C_l) satisfies
// (a) a segment of Z is an excursion Q of the main cycle (a path between
//     main-cycle vertices i < j, internally disjoint from it, p = |Q| edges,
//     p - 1 <= n - M internal vertices, p <= l - 1) whose cycles with the two
//     arcs, of lengths p + d and p + M - d (d = j - i), are odd and in T, or
// (b) Z has at most one vertex on the main cycle (so l - 1 <= n - M).
// Returns false if, for some odd l, neither (a) nor (b) is possible (T is
// then not realisable). With encode = true, adds for every odd l the clause
// "(a) or (b)" on the arc variables of C_l, unless enumerating the possible
// excursions would exceed a size cap (the clauses are then omitted: a partial
// disjunction would not be valid).
bool Problem::parity(bool encode) {
  if (M_ % 2) return true;
  std::vector<int> odd;
  for (int L = 3; L < M_; L++)
    if (in_T(L) && (L % 2)) odd.push_back(L);
  if (odd.empty()) return true;
  const int k = n_ - M_;
  // (i, j, p) triples allowed by the lengths, and how many excursions each
  // allows (ordered choices of p - 1 distinct vertices off the main cycle)
  struct Kind {
    int i, j, p;
    double count;
  };
  std::vector<Kind> kinds;
  for (int i = 0; i < M_; i++)
    for (int j = i + 1; j < M_; j++) {
      const int d = j - i;
      for (int p = 1; p <= k + 1; p++) {
        const int a = p + d, b = p + M_ - d;
        if ((a % 2) && in_T(a) && in_T(b)) {
          double c = 1;
          for (int t = 0; t < p - 1; t++) c *= (k - t);
          kinds.push_back({i, j, p, c});
        }
      }
    }
  double total = 0;
  for (int l : odd) {
    bool possible = (l - 1 <= k);
    for (const Kind& kd : kinds)
      if (kd.p <= l - 1) possible = true, total += kd.count;
    if (!possible) return false;
  }
  if (!encode || total > 100000) return true;

  std::vector<int> seq;
  std::vector<char> used(n_, 0);
  for (int l : odd) {
    const Chosen* c = nullptr;
    for (const Chosen& cc : cyc_)
      if (cc.L == l) c = &cc;
    if (!c) fatal("parity: chosen cycle missing");
    std::vector<L3> disj;
    if (l - 1 <= k) {  // (b): C_l has at most one vertex on the main cycle
      L3 b = fresh();
      for (int i = 0; i < M_; i++)
        for (int j = i + 1; j < M_; j++) clause({neg(b), neg(c->in[i]), neg(c->in[j])});
      disj.push_back(b);
    }
    // (a): y -> C_l uses every edge of the excursion (in either direction)
    auto uses = [&](L3 y, int u, int v) { clause({neg(y), c->arc[u][v], c->arc[v][u]}); };
    for (const Kind& kd : kinds) {
      if (kd.p > l - 1) continue;
      if (kd.p == 1) {  // a chord
        L3 y = fresh();
        uses(y, kd.i, kd.j);
        disj.push_back(y);
        continue;
      }
      // i - seq[0] - ... - seq[p-2] - j through distinct external vertices
      auto rec = [&](auto&& self, int t) -> void {
        if (t == kd.p - 1) {
          L3 y = fresh();
          uses(y, kd.i, seq[0]);
          for (int s = 0; s + 1 < t; s++) uses(y, seq[s], seq[s + 1]);
          uses(y, seq[t - 1], kd.j);
          disj.push_back(y);
          return;
        }
        for (int v = M_; v < n_; v++) {
          if (used[v]) continue;
          used[v] = 1;
          seq.push_back(v);
          self(self, t + 1);
          seq.pop_back();
          used[v] = 0;
        }
      };
      rec(rec, 0);
    }
    clause(disj);
  }
  return true;
}

// ------------------------------------------------------- symmetry breaking
// A >=lex B, where position i compares A[i] with B[i].
void Problem::lex_geq(const std::vector<L3>& A, const std::vector<L3>& B) {
  L3 eq = TRUE3;  // all previous positions equal
  const size_t len = A.size();
  for (size_t i = 0; i < len; i++) {
    L3 a = A[i], b = B[i];
    if (a == b) continue;
    clause({neg(eq), a, neg(b)});  // equal prefix => a >= b here
    if (is_const(a) && is_const(b)) return;  // decided at this position
    if (i + 1 == len) return;
    L3 e2 = fresh();  // e2 <-> eq & (a <-> b)
    clause({neg(eq), neg(a), neg(b), e2});
    clause({neg(eq), a, b, e2});
    clause({neg(e2), eq});
    clause({neg(e2), neg(a), b});
    clause({neg(e2), a, neg(b)});
    eq = e2;
  }
}

void Problem::encode_symmetry() {
  std::vector<std::vector<int>> perms;
  std::vector<int> p(n_);
  if (o_.sym_dihedral) {
    for (int r = 1; r < M_; r++) {  // rotations
      for (int v = 0; v < n_; v++) p[v] = v < M_ ? (v + r) % M_ : v;
      perms.push_back(p);
    }
    for (int r = 0; r < M_; r++) {  // reflections
      for (int v = 0; v < n_; v++) p[v] = v < M_ ? ((r - v) % M_ + M_) % M_ : v;
      perms.push_back(p);
    }
  }
  if (o_.sym_ext) {
    for (int a = M_; a < n_; a++)
      for (int b = a + 1; b < n_; b++) {
        for (int v = 0; v < n_; v++) p[v] = v;
        std::swap(p[a], p[b]);
        perms.push_back(p);
      }
  }
  // One global order on the edge variables: row-major (0,1),(0,2),...,(1,2),...
  for (const auto& q : perms) {
    std::vector<L3> A, B;
    for (int u = 0; u < n_; u++)
      for (int v = u + 1; v < n_; v++) {
        A.push_back(X_[u][v]);
        B.push_back(X_[q[u]][q[v]]);
      }
    lex_geq(A, B);
  }
}

// ------------------------------------------------- eager forbidden cycles
void Problem::encode_eager_short() {
  for (int len = 3; len <= std::min(o_.eager_len, n_); len++) {
    if (in_T(len)) continue;
    // all cycles of K_n of this length: seq[0] is the minimum vertex and
    // seq[1] < seq[len-1] (each cycle once)
    std::vector<int> seq(len);
    std::vector<char> used(n_, 0);
    std::vector<L3> cl;
    auto rec = [&](auto&& self, int pos) -> void {
      if (pos == len) {
        if (seq[1] > seq[len - 1]) return;
        cl.clear();
        for (int i = 0; i < len; i++) {
          L3 x = X_[seq[i]][seq[(i + 1) % len]];
          if (x == FALSE3) return;  // cannot occur: clause satisfied
          cl.push_back(neg(x));
        }
        clause(cl);
        return;
      }
      for (int v = seq[0] + 1; v < n_; v++) {
        if (used[v]) continue;
        if (X_[seq[pos - 1]][v] == FALSE3) continue;
        used[v] = 1;
        seq[pos] = v;
        self(self, pos + 1);
        used[v] = 0;
      }
    };
    for (int s = 0; s < n_; s++) {
      seq[0] = s;
      used[s] = 1;
      rec(rec, 1);
      used[s] = 0;
    }
  }
}

void Problem::encode_ears() {
  // Main-cycle vertices i < j split the main cycle into arcs of d = j-i and
  // M-d edges. An ear of e edges from i to j through vertices off the main
  // cycle closes cycles of lengths d+e and M-d+e.
  for (int i = 0; i < M_; i++)
    for (int j = i + 1; j < M_; j++) {
      int d = j - i;
      // 2-ears i - v - j
      if (!in_T(d + 2) || !in_T(M_ - d + 2))
        for (int v = M_; v < n_; v++) clause({neg(X_[i][v]), neg(X_[v][j])});
      // 3-ears i - v - w - j
      if (!in_T(d + 3) || !in_T(M_ - d + 3))
        for (int v = M_; v < n_; v++)
          for (int w = M_; w < n_; w++)
            if (v != w) clause({neg(X_[i][v]), neg(X_[v][w]), neg(X_[w][j])});
    }
}

bool Problem::exclude(const std::vector<int>& seq) {
  const int len = (int)seq.size();
  std::vector<int> ids;
  std::vector<L3> cl;
  for (int i = 0; i < len; i++) {
    int u = seq[i], v = seq[(i + 1) % len];
    ids.push_back(edge_id(u, v));
    cl.push_back(neg(X_[u][v]));
  }
  std::sort(ids.begin(), ids.end());
  if (!excluded_.insert(ids).second) return false;
  clause(cl);
  return true;
}

// ------------------------------------------------------------------ driver
Result Problem::run() {
  Result r;
  if (o_.parity && !parity(false)) {
    r.realizable = false;  // ruled out by the parity lemma, no SAT call
    return r;
  }
  encode_graph();
  cyc_.resize(req_.size());
  for (size_t i = 0; i < req_.size(); i++) encode_cycle(cyc_[i], req_[i]);
  encode_minimal_and_cover();
  if (o_.parity) parity(true);
  encode_symmetry();
  if (o_.eager_len >= 3) encode_eager_short();
  if (o_.ears) encode_ears();
  r.vars = S_.nVars();
  r.clauses = n_clauses_;

  CycleTable table;
  std::vector<std::vector<uint32_t>> forb;
  for (;;) {
    r.rounds++;
    if (!S_.okay() || !S_.solve()) {
      r.realizable = false;
      break;
    }
    Graph g(n_);
    for (int u = 0; u < n_; u++)
      for (int v = u + 1; v < n_; v++)
        if (value(X_[u][v])) g.add_edge(u, v);
    const uint32_t lens = table.build(g, T_, o_.per_round, &forb);
    if ((lens & T_) != T_) fatal("model graph misses a required length (encoding bug)");
    if (lens == T_) {
      r.realizable = true;
      r.witness = g;
      break;
    }
    int added = 0;
    for (int len = 3; len <= n_ && added < o_.per_round; len++)
      for (uint32_t sub : forb[len]) {
        if (added >= o_.per_round) break;
        std::vector<int> seq = table.cycle_on(sub);
        if (exclude(seq)) added++, r.excluded++;
        if (o_.images) {
          std::vector<int> img(seq.size());
          for (int rot = 0; rot < M_; rot++)
            for (int refl = 0; refl < 2; refl++) {
              for (size_t t = 0; t < seq.size(); t++) {
                int v = seq[t];
                if (v < M_) v = refl ? ((rot - v) % M_ + M_) % M_ : (v + rot) % M_;
                img[t] = v;
              }
              if (exclude(img)) r.excluded++;
            }
        }
      }
    if (added == 0) fatal("forbidden cycle found but nothing new to exclude");
  }
  r.conflicts = S_.conflicts;
  return r;
}

}  // namespace

Result decide(int n, uint32_t T, const Options& opt) {
  if (T == 0 || n > MAXN) fatal("decide: bad arguments");
  Problem p(n, T, opt);
  return p.run();
}

}  // namespace cs

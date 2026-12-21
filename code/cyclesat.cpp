// cyclesat.cpp -- exact computation of R(n), the family of cycle sets of graphs on <= n vertices
// (OEIS A399654 counts |R(n)|), by SAT with lazily added forbidden-cycle clauses.
//
// For each candidate set T (a subset of {3..n}) with M = max T we decide whether some graph on
// at most n vertices has cycle set exactly T.  The statements and proofs are in proof.md:
//  (F1) a witness can be padded with isolated vertices to exactly n vertices (Lemma 1);
//  (F2) an edge-minimal witness W is the union of one chosen cycle C_L of each length L in T
//       (Lemma 2);
//  (F3) W can be relabelled so that C_M is 0,1,...,M-1,0 and so that its edge vector, listed in
//       row-major order of the pairs (u < v), is lexicographically largest in its orbit under
//       D_M x Sym({M..n-1}) (Lemma 3).  All symmetry-breaking constraints below (dihedral
//       lex-leader, ordered base rows of the extra vertices, used prefix) are consequences of
//       this single property (Corollary 4), so one labelled witness satisfies all of them;
//  (F4) each chosen cycle C_L (L < M) is written from its smallest vertex, in the direction with
//       pos1 < pos(L-1) (Lemma 3 (d)).
// The CNF encodes (F2)-(F4) and requires every chosen cycle to be present; it is satisfiable
// whenever T is realizable.  Forbidden cycles (lengths not in T) are excluded lazily: every
// model is checked exactly, and for each forbidden cycle found the clause "not all of its
// edges" is added (sound: no witness contains it).  Triangles and 4-cycles of forbidden
// lengths are excluded eagerly.  UNSAT therefore proves that T is not realizable; a model with
// no forbidden cycle is a witness, re-checked by the exact subset DP (and by a DFS when that
// finishes within its step budget).
//
// Usage: cyclesat N_MIN N_MAX THREADS OUTDIR
//   Reads OUTDIR/R<N_MIN-1>.txt (if N_MIN > 3; every witness in it is re-checked), then for
//   n = N_MIN..N_MAX decides every subset of {3..n} not already in R(n-1) (Lemma 1) and writes
//   OUTDIR/R<n>.txt (one line per realizable set: mask, order, witness edges; bit L of the mask
//   stands for length L) and OUTDIR/stats<n>.txt (one line per decided candidate: mask,
//   realizable, SAT rounds, cuts, seconds).  Every decision is appended at once, with a
//   checksum, to OUTDIR/ckpt<n>.txt, whose first line identifies the run (n, switches,
//   fingerprint of the candidate list).  An interrupted run is resumed only with RESUME=1 and
//   only from a checkpoint of the same run; witnesses read back are re-checked.  For a
//   reproduction use an empty OUTDIR (plus the seed file R<N_MIN-1>.txt).
// Switches (environment): MAXCUT (forbidden cycles added per round, default 1024),
//   NODIHEDRAL (omit the dihedral constraints), EAGER5 (also exclude forbidden 5-cycles
//   eagerly).  None of them affects correctness.
// Bench mode: cyclesat N N THREADS -bench < masks   (decides the given masks at order N).
#include "cadical.hpp"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <cerrno>
#include <fcntl.h>
#include <sys/file.h>
#include <unistd.h>
#include <vector>

static const int MAXN = 20;
typedef uint32_t u32;

static inline int popc(u32 x) { return __builtin_popcount(x); }

// ---------------------------------------------------------------------------------------
// Spectrum routines
// ---------------------------------------------------------------------------------------

// (A) depth-first enumeration of simple cycles; returns -1 if the step budget is exceeded.
static thread_local long long dfs_steps;  // per thread: decide() runs in several threads
static void dfs_cyc(const u32 *adj, int s, int v, u32 used, int len, u32 &spec, long long budget) {
    if (dfs_steps > budget) return;
    dfs_steps++;
    u32 nb = adj[v];
    if (len >= 3 && ((nb >> s) & 1)) spec |= 1u << len;
    u32 ext = nb & ~used & ~((2u << s) - 1);  // vertices > s, unused
    while (ext) {
        int w = __builtin_ctz(ext); ext &= ext - 1;
        dfs_cyc(adj, s, w, used | (1u << w), len + 1, spec, budget);
    }
}
static long long spectrum_dfs(const u32 *adj, int n, long long budget) {
    u32 spec = 0;
    dfs_steps = 0;
    for (int s = 0; s < n; s++) dfs_cyc(adj, s, s, 1u << s, 1, spec, budget);
    if (dfs_steps > budget) return -1;
    return spec;
}

// (B) subset dynamic programming (Hamiltonian paths from the minimum vertex).
struct SubsetDP {
    std::vector<u32> reach;  // indexed by local mask (bit 0 = start s)
    SubsetDP() : reach(1u << MAXN) {}
    // Returns the spectrum. If want_len != 0, also returns one cycle of each forbidden length
    // (not in allowed) found, up to max_out cycles, as vertex sequences.
    u32 run(const u32 *adj, int n, u32 allowed, int max_out, std::vector<std::vector<int>> *out) {
        u32 spec = 0;
        for (int s = 0; s + 2 < n; s++) {
            int m = n - s;               // local vertices s..n-1 -> bits 0..m-1
            u32 lim = 1u << m;
            u32 ladj[MAXN];
            for (int i = 0; i < m; i++) ladj[i] = adj[s + i] >> s;
            std::fill(reach.begin(), reach.begin() + lim, 0u);
            reach[1] = 1;
            for (u32 mask = 1; mask < lim; mask += 2) {
                u32 r = reach[mask];
                if (!r) continue;
                int k = popc(mask);
                if (k >= 3 && (r & ladj[0])) {
                    u32 bit = 1u << k;
                    if (!(allowed & bit) && out && (int)out->size() < max_out) {
                        // reconstruct one cycle through this mask
                        u32 ends = r & ladj[0];
                        int v = __builtin_ctz(ends);
                        std::vector<int> cyc;
                        u32 cur = mask;
                        while (true) {
                            cyc.push_back(v + s);
                            if (cur == 1u) break;
                            u32 prev = cur ^ (1u << v);
                            u32 cand = reach[prev] & ladj[v];
                            v = __builtin_ctz(cand);
                            cur = prev;
                        }
                        out->push_back(cyc);
                    }
                    spec |= bit;
                }
                u32 rr = r;
                while (rr) {
                    int v = __builtin_ctz(rr); rr &= rr - 1;
                    u32 ext = ladj[v] & ~mask & (lim - 1);
                    while (ext) {
                        int w = __builtin_ctz(ext); ext &= ext - 1;
                        reach[mask | (1u << w)] |= 1u << w;
                    }
                }
            }
        }
        return spec;
    }
};

// forbidden cycles by depth-first search, preferring to stop early; returns false if budget hit
static bool forb_dfs(const u32 *adj, int n, u32 allowed, int max_out, long long budget,
                     std::vector<std::vector<int>> &out) {
    long long steps = 0;
    int path[MAXN + 1];
    for (int s = 0; s < n && (int)out.size() < max_out; s++) {
        // iterative DFS over simple paths from s through vertices > s
        struct Frame { int v; u32 ext; };
        Frame st[MAXN + 1];
        int depth = 0;
        path[0] = s;
        u32 used = 1u << s;
        st[0].v = s; st[0].ext = adj[s] & ~((2u << s) - 1);
        while (depth >= 0) {
            if (++steps > budget) return false;
            Frame &f = st[depth];
            if (!f.ext) { used &= ~(1u << f.v); depth--; continue; }
            int w = __builtin_ctz(f.ext); f.ext &= f.ext - 1;
            if (used & (1u << w)) continue;
            depth++;
            path[depth] = w; used |= 1u << w;
            st[depth].v = w; st[depth].ext = adj[w] & ~((2u << s) - 1) & ~used;
            int len = depth + 1;
            if (len >= 3 && ((adj[w] >> s) & 1) && path[1] < w && !((allowed >> len) & 1)) {
                out.push_back(std::vector<int>(path, path + depth + 1));
                if ((int)out.size() >= max_out) return true;
            }
        }
    }
    return true;
}

// ---------------------------------------------------------------------------------------
// SAT encoding
// ---------------------------------------------------------------------------------------
struct Result { bool ok; std::vector<std::pair<int,int>> edges; long long rounds, cuts; double secs; };

static bool dihedral = true;
static int maxcut = 1024;   // forbidden cycles added per round (benchmark: 1024 best of 64..1e5)
static bool eager5 = false;

struct Encoder {
    int n, M; u32 T;
    int nv = 0;
    int ev[MAXN][MAXN];
    CaDiCaL::Solver *S;
    std::vector<int> edgevars;
    int newvar() { return ++nv; }
    void cl(std::initializer_list<int> l) { for (int x : l) S->add(x); S->add(0); }
    void clv(const std::vector<int> &l) { for (int x : l) S->add(x); S->add(0); }
    int x(int u, int v) { return u < v ? ev[u][v] : ev[v][u]; }

    void encode() {
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) { ev[u][v] = newvar(); edgevars.push_back(ev[u][v]); }
        // base cycle
        bool base[MAXN][MAXN] = {};
        for (int i = 0; i < M; i++) { int a = i, b = (i + 1) % M; base[std::min(a,b)][std::max(a,b)] = true; cl({x(a, b)}); }
        std::vector<std::vector<int>> cover(n * n);
        for (int L = 3; L < M; L++) {
            if (!((T >> L) & 1)) continue;
            std::vector<std::vector<int>> Y(L, std::vector<int>(n));
            for (int i = 0; i < L; i++) for (int v = 0; v < n; v++) Y[i][v] = newvar();
            for (int i = 0; i < L; i++) {
                std::vector<int> c; for (int v = 0; v < n; v++) c.push_back(Y[i][v]); clv(c);
                for (int v = 0; v < n; v++) for (int w = v + 1; w < n; w++) cl({-Y[i][v], -Y[i][w]});
            }
            for (int v = 0; v < n; v++) for (int i = 0; i < L; i++) for (int j = i + 1; j < L; j++) cl({-Y[i][v], -Y[j][v]});
            for (int i = 0; i < L; i++) {
                int j = (i + 1) % L;
                for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) {
                    if (u == v) continue;
                    int t = newvar();
                    cl({-t, Y[i][u]}); cl({-t, Y[j][v]}); cl({t, -Y[i][u], -Y[j][v]}); cl({-t, x(u, v)});
                    cover[std::min(u,v) * n + std::max(u,v)].push_back(t);
                }
            }
            for (int v = 0; v < n; v++) for (int u = 0; u < v; u++) {
                for (int i = 1; i < L; i++) cl({-Y[0][v], -Y[i][u]});
                cl({-Y[1][v], -Y[L - 1][u]});
            }
        }
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) {
            if (base[u][v]) continue;
            std::vector<int> c{-x(u, v)};
            for (int t : cover[u * n + v]) c.push_back(t);
            clv(c);
        }
        // extra vertices: used prefix and lexicographically non-increasing base rows
        std::vector<int> used(n, 0);
        for (int j = M; j < n; j++) {
            used[j] = newvar();
            std::vector<int> c{-used[j]};
            for (int k = 0; k < n; k++) if (k != j) { cl({-x(j, k), used[j]}); c.push_back(x(j, k)); }
            clv(c);
        }
        for (int j = M + 1; j < n; j++) cl({-used[j], used[j - 1]});
        for (int j = M; j + 1 < n; j++) {
            // row(j) >=_lex row(j+1) on columns 0..M-1: eq_k = rows equal on columns < k
            int eq = 0;  // eq var for prefix; 0 means "true" at k=0
            for (int k = 0; k < M; k++) {
                int a = x(j, k), b = x(j + 1, k);
                // if equal so far, then not (a=0 and b=1)
                if (eq) cl({-eq, a, -b}); else cl({a, -b});
                if (k + 1 < M) {
                    int e2 = newvar();
                    // e2 -> eq and (a == b)
                    if (eq) cl({-e2, eq});
                    cl({-e2, a, -b}); cl({-e2, -a, b});
                    // eq and a==b -> e2
                    if (eq) { cl({e2, -eq, a, b}); cl({e2, -eq, -a, -b}); }
                    else { cl({e2, a, b}); cl({e2, -a, -b}); }
                    eq = e2;
                }
            }
            // ties are allowed (equal rows), then used(j+1) -> used(j) already holds
        }
        // dihedral symmetry of the base cycle: the edge vector, listed in row-major order of
        // (min endpoint, max endpoint), must be lexicographically >= its image under every
        // non-trivial rotation/reflection of 0..M-1 (extra vertices fixed).  This is the
        // lex-leader rule for the same ordering as the extra-vertex rule above (which compares
        // rows on columns 0..M-1, i.e. a prefix of the lex-leader comparison for a transposition
        // of two extra vertices), so all symmetry-breaking constraints are simultaneously
        // satisfiable by the lex-largest member of the orbit of any witness.
        if (dihedral) {
            std::vector<std::pair<int,int>> order;
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) order.push_back({u, v});
            for (int refl = 0; refl < 2; refl++) for (int r = 0; r < M; r++) {
                if (!refl && r == 0) continue;
                auto sg = [&](int v) { if (v >= M) return v; int w = refl ? (M - v) % M : v; return (w + r) % M; };
                std::vector<int> A, B;
                for (auto &e : order) {
                    int a = x(e.first, e.second), b = x(sg(e.first), sg(e.second));
                    if (a == b) continue;
                    A.push_back(a); B.push_back(b);
                }
                int eq = 0;
                for (size_t i = 0; i < A.size(); i++) {
                    if (eq) cl({-eq, A[i], -B[i]}); else cl({A[i], -B[i]});
                    if (i + 1 < A.size()) {
                        int e2 = newvar();
                        if (eq) { cl({-eq, -A[i], -B[i], e2}); cl({-eq, A[i], B[i], e2}); }
                        else { cl({-A[i], -B[i], e2}); cl({A[i], B[i], e2}); }
                        eq = e2;
                    }
                }
            }
        }
        // eager exclusion of forbidden triangles and 4-cycles
        if (!((T >> 3) & 1))
            for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++)
                cl({-x(a, b), -x(b, c), -x(a, c)});
        if (!((T >> 4) & 1) && n >= 4)
            for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) for (int d = c + 1; d < n; d++) {
                cl({-x(a, b), -x(b, c), -x(c, d), -x(a, d)});
                cl({-x(a, b), -x(b, d), -x(c, d), -x(a, c)});
                cl({-x(a, c), -x(b, c), -x(b, d), -x(a, d)});
            }
        if (eager5 && !((T >> 5) & 1) && n >= 5) {
            int vv[5];
            for (vv[0] = 0; vv[0] < n; vv[0]++) for (vv[1] = vv[0] + 1; vv[1] < n; vv[1]++)
            for (vv[2] = vv[1] + 1; vv[2] < n; vv[2]++) for (vv[3] = vv[2] + 1; vv[3] < n; vv[3]++)
            for (vv[4] = vv[3] + 1; vv[4] < n; vv[4]++) {
                // the 12 cyclic orders of 5 vertices with vv[0] first: permutations of the other 4
                // up to reversal
                int p[4] = {1, 2, 3, 4};
                do {
                    if (p[0] > p[3]) continue;  // fix orientation
                    cl({-x(vv[0], vv[p[0]]), -x(vv[p[0]], vv[p[1]]), -x(vv[p[1]], vv[p[2]]), -x(vv[p[2]], vv[p[3]]), -x(vv[p[3]], vv[0])});
                } while (std::next_permutation(p, p + 4));
            }
        }
        for (int e : edgevars) S->phase(-e);
    }
};

static Result decide(u32 T, int n, SubsetDP &dp) {
    Result R{false, {}, 0, 0, 0};
    auto t0 = std::chrono::steady_clock::now();
    int M = 31 - __builtin_clz(T);
    if (M > n) { R.ok = false; return R; }
    if (T == (1u << M)) {
        R.ok = true;
        for (int i = 0; i < M; i++) R.edges.push_back({i, (i + 1) % M});
        return R;
    }
    CaDiCaL::Solver S;
    Encoder E; E.n = n; E.M = M; E.T = T; E.S = &S;
    E.encode();
    const int MAXCUT = maxcut;
    while (true) {
        int res = S.solve();
        if (res == 20) { R.ok = false; break; }
        if (res != 10) { fprintf(stderr, "solver error\n"); exit(1); }
        R.rounds++;
        u32 adj[MAXN] = {};
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++)
            if (S.val(E.ev[u][v]) > 0) { adj[u] |= 1u << v; adj[v] |= 1u << u; }
        std::vector<std::vector<int>> cyc;
        bool done = forb_dfs(adj, n, T, MAXCUT, 200000, cyc);
        if (!done) { cyc.clear(); dp.run(adj, n, T, MAXCUT, &cyc); }
        if (cyc.empty()) {
            // witness: check with both routines
            u32 s1 = dp.run(adj, n, 0xffffffffu, 0, nullptr);
            long long s2 = spectrum_dfs(adj, n, 50000000LL);
            if (s1 != T || (s2 >= 0 && (u32)s2 != T)) { fprintf(stderr, "witness check failed\n"); exit(1); }
            R.ok = true;
            for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) if ((adj[u] >> v) & 1) R.edges.push_back({u, v});
            break;
        }
        for (auto &c : cyc) {
            int L = c.size();
            for (int i = 0; i < L; i++) S.add(-E.x(c[i], c[(i + 1) % L]));
            S.add(0);
            R.cuts++;
        }
    }
    R.secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return R;
}

// ---------------------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------------------
static void die(const std::string &msg) { fprintf(stderr, "cyclesat: %s\n", msg.c_str()); exit(1); }

static long parse_int(const char *s, const char *what, long lo, long hi) {
    char *end; errno = 0;
    long v = strtol(s, &end, 10);
    if (errno || end == s || *end || v < lo || v > hi)
        die(std::string("bad ") + what + " '" + s + "' (expected an integer in [" + std::to_string(lo) + ", " + std::to_string(hi) + "])");
    return v;
}

static u32 fnv32(const char *s, size_t len) {
    u32 h = 2166136261u;
    for (size_t i = 0; i < len; i++) { h ^= (unsigned char)s[i]; h *= 16777619u; }
    return h;
}

typedef std::vector<std::pair<int,int>> Edges;

// Spectrum of a witness given by its edge list on vertices 0..ord-1 (exact, subset DP);
// returns false if an edge is out of range, a loop, or repeated.
static bool witness_spectrum(const Edges &e, int ord, SubsetDP &dp, u32 &spec) {
    u32 adj[MAXN] = {};
    for (auto &uv : e) {
        int a = uv.first, b = uv.second;
        if (a < 0 || b < 0 || a >= ord || b >= ord || a == b || ((adj[a] >> b) & 1)) return false;
        adj[a] |= 1u << b; adj[b] |= 1u << a;
    }
    spec = dp.run(adj, ord, 0xffffffffu, 0, nullptr);
    return true;
}

// Parses " a-b a-b ..." up to the end of the line or a '#'.
static bool parse_edges(const char *p, Edges &e) {
    int a, b, k;
    while (true) {
        while (*p == ' ') p++;
        if (*p == '\n' || *p == '\0' || *p == '#') return true;
        if (sscanf(p, "%d-%d%n", &a, &b, &k) != 2) return false;
        e.push_back({a, b}); p += k;
    }
}

int main(int argc, char **argv) {
    if (argc != 5) die("usage: cyclesat NMIN NMAX THREADS OUTDIR   or   cyclesat N N THREADS -bench < masks");
    int nmin = parse_int(argv[1], "NMIN", 3, MAXN), nmax = parse_int(argv[2], "NMAX", 3, MAXN);
    int threads = parse_int(argv[3], "THREADS", 1, 256);
    if (nmax < nmin) die("NMAX < NMIN");
    std::string outdir = argv[4];
    if (getenv("NODIHEDRAL")) dihedral = false;
    if (getenv("MAXCUT")) maxcut = parse_int(getenv("MAXCUT"), "MAXCUT", 1, 1 << 30);
    if (getenv("EAGER5")) eager5 = true;
    if (outdir == "-bench") {
        // decide the masks given on stdin at order nmin, print one line per mask
        std::vector<u32> masks; unsigned m;
        while (scanf("%u", &m) == 1) {
            if (m < 8 || m % 8 || m >= (2u << nmin)) die("bench: mask " + std::to_string(m) + " is not a nonempty subset of {3..N}");
            masks.push_back(m);
        }
        std::vector<Result> res(masks.size());
        std::atomic<size_t> next(0);
        auto worker = [&]() { SubsetDP dp; while (true) { size_t i = next++; if (i >= masks.size()) break; res[i] = decide(masks[i], nmin, dp); } };
        std::vector<std::thread> th;
        for (int t = 0; t < threads; t++) th.emplace_back(worker);
        for (auto &t : th) t.join();
        double tot = 0;
        for (size_t i = 0; i < masks.size(); i++) { printf("%u %d %lld %lld %.3f\n", masks[i], res[i].ok, res[i].rounds, res[i].cuts, res[i].secs); tot += res[i].secs; }
        printf("total %.2f\n", tot);
        return 0;
    }
    std::map<u32, std::pair<int, Edges>> R;  // mask -> (order at which it was found, witness edges)
    R[0] = {0, {}};
    SubsetDP dp0;
    // load R(nmin-1); every witness is re-checked (exact spectrum), duplicates are refused
    if (nmin > 3) {
        std::string f = outdir + "/R" + std::to_string(nmin - 1) + ".txt";
        FILE *fp = fopen(f.c_str(), "r");
        if (!fp) die("cannot read " + f);
        static char line[1 << 16];
        std::map<u32, int> seen;
        int ln = 0;
        while (fgets(line, sizeof line, fp)) {
            ln++;
            if (line[0] == '\n') continue;
            unsigned mask; int ord, off;
            Edges e;
            if (sscanf(line, "%u %d%n", &mask, &ord, &off) < 2 || !parse_edges(line + off, e)) die(f + ": malformed line " + std::to_string(ln));
            if (seen.count(mask)) die(f + ": duplicate set on line " + std::to_string(ln));
            seen[mask] = 1;
            u32 sp;
            if (ord < 0 || ord > nmin - 1 || (mask && ord < 3) || !witness_spectrum(e, std::max(ord, 1), dp0, sp) || sp != mask)
                die(f + ": witness on line " + std::to_string(ln) + " does not have the stated cycle set");
            R[mask] = {ord, e};
        }
        fclose(fp);
        if (!seen.count(0)) die(f + ": the empty set is missing");
    }
    for (int n = nmin; n <= nmax; n++) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<u32> cands;
        for (u32 m = 8; m < (2u << n); m += 8) if (!R.count(m)) cands.push_back(m);
        // fingerprint of this run: order, switches and the candidate list (hence R(n-1))
        u32 fp = 2166136261u;
        for (u32 c : cands) { char b[16]; int k = snprintf(b, sizeof b, "%u,", c); for (int i = 0; i < k; i++) { fp ^= (unsigned char)b[i]; fp *= 16777619u; } }
        char header[256];
        snprintf(header, sizeof header, "# cyclesat checkpoint v2 n=%d dihedral=%d maxcut=%d eager5=%d candidates=%zu fingerprint=%08x\n",
                 n, dihedral ? 1 : 0, maxcut, eager5 ? 1 : 0, cands.size(), fp);
        std::vector<Result> res(cands.size());
        std::vector<char> done(cands.size(), 0);
        std::string ckname = outdir + "/ckpt" + std::to_string(n) + ".txt";
        // one writer per checkpoint: exclusive lock, held until exit
        std::string lockname = ckname + ".lock";
        int lfd = open(lockname.c_str(), O_CREAT | O_RDWR, 0644);
        if (lfd < 0 || flock(lfd, LOCK_EX | LOCK_NB) != 0) die("cannot lock " + lockname + " (another run on the same OUTDIR and n?)");
        // resume only on request, and only from a checkpoint of the same run (header must match)
        int resumed = 0;
        FILE *fc = fopen(ckname.c_str(), "r");
        if (fc) {
            fseek(fc, 0, SEEK_END);
            long size = ftell(fc);
            rewind(fc);
            if (size > 0 && !getenv("RESUME")) die(ckname + " exists: set RESUME=1 to resume from it, or use an empty OUTDIR");
            static char line[1 << 16];
            long good_end = 0;
            if (size > 0) {
                if (!fgets(line, sizeof line, fc) || strcmp(line, header) != 0) die(ckname + ": header does not match this run");
                good_end = ftell(fc);
            }
            std::map<u32, size_t> idx;
            for (size_t i = 0; i < cands.size(); i++) idx[cands[i]] = i;
            int ln = 1;
            while (fgets(line, sizeof line, fc)) {
                ln++;
                size_t len = strlen(line);
                if (line[len - 1] != '\n') break;                  // torn last line: dropped below
                char *hash = strrchr(line, '#');
                unsigned sum;
                if (!hash || sscanf(hash, "#%8x", &sum) != 1 || fnv32(line, hash - line) != sum)
                    die(ckname + ": bad checksum on line " + std::to_string(ln));
                unsigned mask; int ok, off; long long rounds, cuts; double secs;
                Edges e;
                if (sscanf(line, "%u %d %lld %lld %lf%n", &mask, &ok, &rounds, &cuts, &secs, &off) < 5 || (ok != 0 && ok != 1) || !parse_edges(line + off, e))
                    die(ckname + ": malformed line " + std::to_string(ln));
                auto it = idx.find(mask);
                if (it == idx.end()) die(ckname + ": line " + std::to_string(ln) + ": mask is not a candidate");
                if (done[it->second]) {
                    if (res[it->second].ok != (ok == 1)) die(ckname + ": conflicting duplicate on line " + std::to_string(ln));
                    good_end = ftell(fc);
                    continue;
                }
                u32 sp;
                if (ok && (!witness_spectrum(e, n, dp0, sp) || sp != mask)) die(ckname + ": bad witness on line " + std::to_string(ln));
                res[it->second] = Result{ok == 1, e, rounds, cuts, secs};
                done[it->second] = 1; resumed++;
                good_end = ftell(fc);
            }
            fclose(fc);
            if (truncate(ckname.c_str(), good_end) != 0) die("cannot truncate " + ckname);
        }
        FILE *fck = fopen(ckname.c_str(), "a");
        if (!fck) die("cannot write " + ckname);
        fseek(fck, 0, SEEK_END);
        if (ftell(fck) == 0) { fputs(header, fck); fflush(fck); }
        std::mutex ckmu;
        std::atomic<size_t> next(0);
        auto worker = [&]() {
            SubsetDP dp;
            char rec[1 << 14];
            while (true) {
                size_t i = next++;
                if (i >= cands.size()) break;
                if (done[i]) continue;
                Result r = decide(cands[i], n, dp);
                int k = snprintf(rec, sizeof rec, "%u %d %lld %lld %.3f", cands[i], r.ok ? 1 : 0, r.rounds, r.cuts, r.secs);
                for (auto &e : r.edges) k += snprintf(rec + k, sizeof rec - k, " %d-%d", e.first, e.second);
                k += snprintf(rec + k, sizeof rec - k, " ");
                u32 sum = fnv32(rec, k);
                std::lock_guard<std::mutex> g(ckmu);
                res[i] = r; done[i] = 1;
                fprintf(fck, "%s#%08x\n", rec, sum);
                fflush(fck);
            }
        };
        std::vector<std::thread> th;
        for (int t = 0; t < threads; t++) th.emplace_back(worker);
        for (auto &t : th) t.join();
        fclose(fck);
        for (size_t i = 0; i < cands.size(); i++) if (!done[i]) die("internal error: undecided candidate");
        if (resumed) { printf("n=%d resumed %d decisions from %s\n", n, resumed, ckname.c_str()); fflush(stdout); }
        FILE *fs = fopen((outdir + "/stats" + std::to_string(n) + ".txt").c_str(), "w");
        if (!fs) die("cannot write stats file");
        double cpu = 0; int newok = 0;
        for (size_t i = 0; i < cands.size(); i++) {
            fprintf(fs, "%u %d %lld %lld %.3f\n", cands[i], res[i].ok ? 1 : 0, res[i].rounds, res[i].cuts, res[i].secs);
            cpu += res[i].secs;
            if (res[i].ok) { R[cands[i]] = {n, res[i].edges}; newok++; }
        }
        fclose(fs);
        FILE *fr = fopen((outdir + "/R" + std::to_string(n) + ".txt").c_str(), "w");
        if (!fr) die("cannot write R file");
        for (auto &kv : R) {
            fprintf(fr, "%u %d", kv.first, kv.second.first);
            for (auto &e : kv.second.second) fprintf(fr, " %d-%d", e.first, e.second);
            fprintf(fr, "\n");
        }
        fclose(fr);
        double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("n=%d a(n)=%zu sat_candidates=%zu sat_new=%d resumed=%d wall=%.1fs sat_cpu=%.1fs\n",
               n, R.size(), cands.size(), newok, resumed, wall, cpu);
        fflush(stdout);
        close(lfd);
    }
    return 0;
}

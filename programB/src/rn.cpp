// Driver: computes R(n), the family of cycle sets of graphs on at most n
// vertices, level by level. See README.md.
#include <time.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include "encoder.hpp"
#include "graph.hpp"

using namespace cs;

namespace {

using Family = std::map<uint32_t, Graph>;  // cycle set -> witness

constexpr uint64_t kDfsBudget = 4000000000ULL;

double cpu_now() {
  timespec ts;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

[[noreturn]] void die(const std::string& msg) {
  std::fprintf(stderr, "error: %s\n", msg.c_str());
  std::exit(2);
}

// Both routines must return exactly T.
bool verify(const Graph& g, uint32_t T, std::string* why) {
  uint32_t a = cycle_lengths_dp(g);
  if (a != T) {
    *why = "routine A (subset DP) gives " + set_to_string(a);
    return false;
  }
  uint32_t b = 0;
  if (!cycle_lengths_dfs(g, kDfsBudget, &b)) {
    *why = "routine B (DFS) exceeded its budget";
    return false;
  }
  if (b != T) {
    *why = "routine B (DFS) gives " + set_to_string(b);
    return false;
  }
  return true;
}

// Greedy edge deletion keeping the cycle set; one pass gives an edge-minimal
// graph (an edge that cannot be deleted never becomes deletable later).
Graph minimize(Graph g, uint32_t T) {
  for (auto [u, v] : g.edges()) {
    g.del_edge(u, v);
    if (cycle_lengths_dp(g) != T) g.add_edge(u, v);
  }
  return g;
}

Graph pad(const Graph& g, int n) {
  Graph h(n);
  for (auto [u, v] : g.edges()) h.add_edge(u, v);
  return h;
}

// Identifies vertex n1-1 of g1 with vertex 0 of g2: n1+n2-1 vertices, and the
// cycle set is the union (every cycle lies in one of the two parts).
Graph glue(const Graph& g1, int n1, const Graph& g2, int n2) {
  Graph h(n1 + n2 - 1);
  for (auto [u, v] : g1.edges()) h.add_edge(u, v);
  for (auto [u, v] : g2.edges()) h.add_edge(u + n1 - 1, v + n1 - 1);
  return h;
}

std::string level_path(const std::string& dir, const char* stem, int n, const char* ext) {
  return dir + "/" + stem + std::to_string(n) + ext;
}

void write_family(const std::string& path, const Family& F) {
  std::string tmp = path + ".tmp";
  FILE* f = std::fopen(tmp.c_str(), "w");
  if (!f) die("cannot write " + tmp);
  for (const auto& [T, g] : F) {
    std::fprintf(f, "%u", T);
    for (auto [u, v] : g.edges()) std::fprintf(f, " %d-%d", u, v);
    std::fprintf(f, "\n");
  }
  std::fclose(f);
  if (std::rename(tmp.c_str(), path.c_str()) != 0) die("cannot rename " + tmp);
}

bool load_family(const std::string& path, int n, Family* F) {
  std::ifstream in(path);
  if (!in) return false;
  F->clear();
  std::string line;
  while (std::getline(in, line)) {
    if (line.empty()) continue;
    std::istringstream ls(line);
    unsigned long T;
    if (!(ls >> T)) die("bad line in " + path);
    std::string rest;
    std::getline(ls, rest);
    Graph g;
    if (!parse_edges(rest, n, &g)) die("bad edge list in " + path);
    if (cycle_lengths_dp(g) != (uint32_t)T) die("witness does not realise its set in " + path);
    (*F)[(uint32_t)T] = g;
  }
  return true;
}

struct Args {
  int from = 3, to = -1;
  std::string dir = ".";
  bool use_union = true;
  bool resume = false;
  int single_n = -1;
  uint32_t single_T = 0;
  int progress = 500;
  Options opt;
};

uint32_t parse_set(const std::string& s) {
  uint32_t T = 0;
  std::stringstream ss(s);
  std::string tok;
  while (std::getline(ss, tok, ',')) {
    int L = std::atoi(tok.c_str());
    if (L < 3 || L > 31) die("bad length " + tok);
    T |= 1u << L;
  }
  return T;
}

void usage() {
  std::fprintf(stderr,
               "usage: rn --to N [--from A] [--dir D] [--resume] [--no-union] [encoding options]\n"
               "       rn --n N --set a,b,c [encoding options]\n"
               "encoding options: --no-minimal --no-cover --no-dihedral --no-ext --no-orient\n"
               "                  --no-card --no-parity --eager K --no-ears --per-round K --images\n");
  std::exit(1);
}

Args parse_args(int argc, char** argv) {
  Args a;
  for (int i = 1; i < argc; i++) {
    std::string s = argv[i];
    auto next = [&]() -> std::string {
      if (i + 1 >= argc) usage();
      return argv[++i];
    };
    if (s == "--to") a.to = std::atoi(next().c_str());
    else if (s == "--from") a.from = std::atoi(next().c_str());
    else if (s == "--dir") a.dir = next();
    else if (s == "--resume") a.resume = true;
    else if (s == "--no-union") a.use_union = false;
    else if (s == "--progress") a.progress = std::atoi(next().c_str());
    else if (s == "--n") a.single_n = std::atoi(next().c_str());
    else if (s == "--set") a.single_T = parse_set(next());
    else if (s == "--no-minimal") a.opt.minimal = false;
    else if (s == "--no-cover") a.opt.cover = false;
    else if (s == "--no-dihedral") a.opt.sym_dihedral = false;
    else if (s == "--no-ext") a.opt.sym_ext = false;
    else if (s == "--no-orient") a.opt.orient = false;
    else if (s == "--no-card") a.opt.card = false;
    else if (s == "--no-parity") a.opt.parity = false;
    else if (s == "--eager") a.opt.eager_len = std::atoi(next().c_str());
    else if (s == "--no-ears") a.opt.ears = false;
    else if (s == "--per-round") a.opt.per_round = std::atoi(next().c_str());
    else if (s == "--images") a.opt.images = true;
    else usage();
  }
  return a;
}

std::string options_string(const Args& a) {
  const Options& o = a.opt;
  std::string s = std::string("solver=") + solver_name() + " ";
  s += std::string("union=") + (a.use_union ? "1" : "0");
  s += std::string(" minimal=") + (o.minimal ? "1" : "0");
  s += std::string(" cover=") + (o.cover ? "1" : "0");
  s += std::string(" dihedral=") + (o.sym_dihedral ? "1" : "0");
  s += std::string(" ext=") + (o.sym_ext ? "1" : "0");
  s += std::string(" orient=") + (o.orient ? "1" : "0");
  s += std::string(" card=") + (o.card ? "1" : "0");
  s += std::string(" parity=") + (o.parity ? "1" : "0");
  s += " eager=" + std::to_string(o.eager_len);
  s += std::string(" ears=") + (o.ears ? "1" : "0");
  s += " per_round=" + std::to_string(o.per_round);
  s += std::string(" images=") + (o.images ? "1" : "0");
  return s;
}

int single(const Args& a) {
  const int n = a.single_n;
  const uint32_t T = a.single_T;
  if (n < 3 || n > MAXN || T == 0 || (T >> (n + 1))) die("bad --n/--set");
  double t0 = cpu_now();
  Result r = decide(n, T, a.opt);
  double dt = cpu_now() - t0;
  std::printf("n=%d T=%s (%u): %s rounds=%d excluded=%ld conflicts=%llu vars=%d clauses=%ld cpu=%.3fs\n",
              n, set_to_string(T).c_str(), T, r.realizable ? "REALISABLE" : "NOT REALISABLE",
              r.rounds, r.excluded, (unsigned long long)r.conflicts, r.vars, r.clauses, dt);
  if (!r.realizable && a.opt.cover)
    std::printf("note: assumes T is not in R(n-1), as in the driver; use --no-cover for an "
                "unconditional answer\n");
  if (r.realizable) {
    Graph g = minimize(r.witness, T);
    std::string why;
    if (!verify(g, T, &why)) die("witness check failed: " + why);
    std::printf("witness (edge-minimal, checked by both routines): %s\n", edges_to_string(g).c_str());
  }
  return 0;
}

// Previously logged decisions of this level (for --resume). A line cut by an
// interruption either fails these checks or carries a witness that fails
// verification later; in both cases the candidate is simply decided again.
struct Logged {
  bool realizable;
  std::string edges;
  std::string line;
  int rounds;
  double cpu;
};

std::map<uint32_t, Logged> read_log(const std::string& path) {
  std::map<uint32_t, Logged> m;
  std::ifstream in(path);
  std::string line;
  while (std::getline(in, line)) {
    if (line.empty() || line[0] == '#') continue;
    std::vector<std::string> f;
    std::stringstream ss(line);
    std::string tok;
    while (std::getline(ss, tok, '\t')) f.push_back(tok);
    if (f.size() < 10) continue;
    const bool sat = f[3] == "SAT";
    if (!sat && f[3] != "UNSAT") continue;
    if (sat && f.size() < 11) continue;
    if (!sat && f.size() != 10) continue;
    m[(uint32_t)std::stoul(f[1])] = {sat, sat ? f[10] : "", line, std::atoi(f[4].c_str()),
                                     std::atof(f[9].c_str())};
  }
  return m;
}

}  // namespace

int main(int argc, char** argv) {
  Args a = parse_args(argc, argv);
  if (a.single_n >= 0) return single(a);
  if (a.to < 0 || a.to > MAXN - 1 || a.from < 3) usage();
  const int N = a.to;
  std::vector<Family> R(N + 1);
  for (int n = 0; n <= std::min(2, N); n++) R[n][0u] = Graph(n);
  for (int n = 3; n < a.from; n++)
    if (!load_family(level_path(a.dir, "R", n, ".txt"), n, &R[n]))
      die("missing " + level_path(a.dir, "R", n, ".txt") + " (needed by --from)");
  if (a.from <= 3)
    for (int n = 0; n <= std::min(2, N); n++) write_family(level_path(a.dir, "R", n, ".txt"), R[n]);

  std::string summary_path = a.dir + "/summary.tsv";
  FILE* summ = std::fopen(summary_path.c_str(), "a");
  if (!summ) die("cannot open " + summary_path);
  std::fprintf(summ, "# options: %s\n", options_string(a).c_str());
  std::fprintf(summ,
               "# n\t|R(n)|\tnew\tnew_by_union\tsat_calls\tsat_realisable\tsat_unrealisable\t"
               "cpu_total_s\tcpu_sat_s\tcpu_max_s\tset_of_max\trounds_total\n");
  std::fflush(summ);

  for (int n = std::max(3, a.from); n <= N; n++) {
    const double level_t0 = cpu_now();
    Family cur;
    for (const auto& [T, g] : R[n - 1]) cur[T] = pad(g, n);
    const size_t prev_size = cur.size();

    std::string log_path = level_path(a.dir, "log", n, ".tsv");
    std::map<uint32_t, Logged> logged;
    if (a.resume) logged = read_log(log_path);
    FILE* log = std::fopen(log_path.c_str(), "w");  // rewritten in full
    if (!log) die("cannot open " + log_path);
    std::fprintf(log, "# options: %s\n", options_string(a).c_str());
    std::fprintf(log, "# n\tmask\tset\tdecision\trounds\texcluded\tconflicts\tvars\tclauses\tcpu_s\twitness\n");

    // 1. Union closure: a graph with a cut vertex realises T1 u T2.
    size_t n_union = 0;
    if (a.use_union) {
      for (int n1 = 3; 2 * n1 <= n + 1; n1++) {
        const int n2 = n + 1 - n1;
        for (const auto& [T1, g1] : R[n1]) {
          if (!T1) continue;
          for (const auto& [T2, g2] : R[n2]) {
            if (!T2) continue;
            const uint32_t T = T1 | T2;
            if (cur.count(T)) continue;
            Graph g = minimize(glue(pad(g1, n1), n1, pad(g2, n2), n2), T);
            std::string why;
            if (!verify(g, T, &why)) die("union witness check failed: " + why);
            cur[T] = g;
            n_union++;
            std::fprintf(log, "%d\t%u\t%s\tUNION\t0\t0\t0\t0\t0\t0\t%s\n", n, T,
                         set_to_string(T).c_str(), edges_to_string(g).c_str());
          }
        }
      }
      std::fflush(log);
    }

    // 2. SAT on every other subset of {3..n}.
    size_t calls = 0, n_sat = 0, n_unsat = 0;
    double cpu_sat = 0, cpu_max = 0;
    uint32_t T_max = 0;
    long rounds_total = 0;
    const uint32_t subsets = 1u << (n - 2);
    for (uint32_t s = 1; s < subsets; s++) {
      const uint32_t T = s << 3;
      if (cur.count(T)) continue;
      calls++;
      auto it = logged.find(T);
      if (it != logged.end()) {  // decided in an earlier (interrupted) run
        bool reuse = true;
        Graph g;
        if (it->second.realizable) {
          std::string why;
          reuse = parse_edges(it->second.edges, n, &g) && verify(g, T, &why);
        }
        if (reuse) {
          if (it->second.realizable) cur[T] = g, n_sat++;
          else n_unsat++;
          cpu_sat += it->second.cpu;
          rounds_total += it->second.rounds;
          if (it->second.cpu > cpu_max) cpu_max = it->second.cpu, T_max = T;
          std::fprintf(log, "%s\n", it->second.line.c_str());
          continue;
        }
      }
      const double t0 = cpu_now();
      Result r = decide(n, T, a.opt);
      std::string wit;
      if (r.realizable) {
        Graph g = minimize(r.witness, T);
        std::string why;
        if (!verify(g, T, &why))
          die("witness check failed for " + set_to_string(T) + ": " + why);
        cur[T] = g;
        wit = edges_to_string(g);
        n_sat++;
      } else {
        n_unsat++;
      }
      const double dt = cpu_now() - t0;
      cpu_sat += dt;
      rounds_total += r.rounds;
      if (dt > cpu_max) cpu_max = dt, T_max = T;
      std::fprintf(log, "%d\t%u\t%s\t%s\t%d\t%ld\t%llu\t%d\t%ld\t%.4f\t%s\n", n, T,
                   set_to_string(T).c_str(), r.realizable ? "SAT" : "UNSAT", r.rounds, r.excluded,
                   (unsigned long long)r.conflicts, r.vars, r.clauses, dt, wit.c_str());
      if (a.progress > 0 && calls % a.progress == 0) {
        std::fflush(log);
        std::fprintf(stderr, "n=%d: %zu SAT calls (%zu realisable), cpu %.1fs\n", n, calls, n_sat,
                     cpu_now() - level_t0);
      }
    }
    std::fclose(log);

    write_family(level_path(a.dir, "R", n, ".txt"), cur);
    const double level_cpu = cpu_now() - level_t0;
    std::fprintf(summ, "%d\t%zu\t%zu\t%zu\t%zu\t%zu\t%zu\t%.2f\t%.2f\t%.3f\t%s\t%ld\n", n,
                 cur.size(), cur.size() - prev_size, n_union, calls, n_sat, n_unsat, level_cpu,
                 cpu_sat, cpu_max, set_to_string(T_max).c_str(), rounds_total);
    std::fflush(summ);
    std::fprintf(stderr, "n=%d: |R(n)| = %zu (new %zu: %zu by union, %zu by SAT; %zu unrealisable) cpu %.2fs\n",
                 n, cur.size(), cur.size() - prev_size, n_union, n_sat, n_unsat, level_cpu);
    R[n] = std::move(cur);
  }
  std::fclose(summ);
  return 0;
}

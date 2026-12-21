// idrup_spot.cpp -- certify "not realizable" answers of Program A with incremental proofs.
//
// Runs the unchanged decision procedure of code/cyclesat.cpp (decide(), the encoder and the
// forbidden-cycle search are included verbatim) on the masks given on stdin, with two
// additions made from the outside:
//   * CaDiCaL writes an IDRUP proof of the whole incremental session (option idrup=1);
//   * every clause the program adds and every solver call is logged to an incremental CNF
//     file (ICNF) by this harness, independently of the solver.
// For each mask the harness prints the program's answer and the two file names; the proof is
// then checked by the independent checker idrup-check (github.com/arminbiere/idrup-check), and
// the clauses added after the first solver call (the lazy cuts) are checked by
// code/check_cuts.py to be exactly the negations of cycles whose length is not in T.
//
// Build:
//   c++ -O2 -std=c++17 -I tools/cadical/src -o code/idrup_spot code/idrup_spot.cpp \
//       tools/cadical/build/libcadical.a -lpthread
// Usage: idrup_spot N OUTDIR < masks     (writes OUTDIR/<mask>.icnf and OUTDIR/<mask>.idrup)
#include "cadical.hpp"
#include <cstdio>
#include <string>
#include <vector>

static FILE *g_icnf = nullptr;          // interaction log of the current decision
static const char *g_proof = nullptr;   // proof path of the current decision
static int g_nedge = 0;                 // edge variables are 1..g_nedge (created first)

namespace CaDiCaL {
// Same interface as Solver for the calls made by cyclesat.cpp; logs every interaction.
class LoggedSolver : public Solver {
    std::vector<int> pending;
  public:
    LoggedSolver() {
        if (g_proof) { set("quiet", 1); set("binary", 0); set("idrup", 1); trace_proof(g_proof); }
        if (g_icnf) fprintf(g_icnf, "p icnf\n");
    }
    void add(int lit) {
        if (g_icnf) {
            if (lit) pending.push_back(lit);
            else {
                fputs("i", g_icnf);
                for (int l : pending) fprintf(g_icnf, " %d", l);
                fputs(" 0\n", g_icnf);
                pending.clear();
            }
        }
        Solver::add(lit);
    }
    int solve() {
        if (g_icnf) fputs("q 0\n", g_icnf);
        int res = Solver::solve();
        if (g_icnf) {
            if (res == 10) {
                // partial assignment: the edge variables (the graph of this round); the proof's
                // 'm' line must agree with it and satisfy every input clause
                fputs("s SATISFIABLE\nv", g_icnf);
                for (int v = 1; v <= g_nedge; v++) fprintf(g_icnf, " %d", val(v) > 0 ? v : -v);
                fputs(" 0\n", g_icnf);
            } else if (res == 20) {
                fputs("s UNSATISFIABLE\nu 0\n", g_icnf);
            }
        }
        return res;
    }
};
}  // namespace CaDiCaL

#define Solver LoggedSolver
#define main cyclesat_main
#include "cyclesat.cpp"
#undef main
#undef Solver

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: idrup_spot N OUTDIR < masks\n"); return 1; }
    int n = atoi(argv[1]);
    g_nedge = n * (n - 1) / 2;
    std::string out = argv[2];
    SubsetDP dp;
    unsigned m;
    while (scanf("%u", &m) == 1) {
        std::string icnf = out + "/" + std::to_string(m) + ".icnf", proof = out + "/" + std::to_string(m) + ".idrup";
        g_icnf = fopen(icnf.c_str(), "w");
        if (!g_icnf) { fprintf(stderr, "cannot write %s\n", icnf.c_str()); return 1; }
        g_proof = proof.c_str();
        Result r = decide(m, n, dp);
        fclose(g_icnf); g_icnf = nullptr; g_proof = nullptr;
        printf("%u %d %lld %lld %.3f\n", m, r.ok ? 1 : 0, r.rounds, r.cuts, r.secs);
        fflush(stdout);
    }
    return 0;
}

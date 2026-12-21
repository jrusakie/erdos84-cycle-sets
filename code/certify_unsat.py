#!/usr/bin/env python3
"""Certify every "not realizable" answer of a Program A run with checked incremental proofs.

Usage: python3 -I code/certify_unsat.py N STATS TMPDIR LOG WORKERS

STATS is the stats<N>.txt file of the run (mask, realizable, rounds, cuts, seconds). For every
mask answered "not realizable" it re-runs the unchanged decision procedure under
code/idrup_spot (which logs all interactions to an ICNF file and lets CaDiCaL write an IDRUP
proof), then
  1. requires the same answer ("not realizable"),
  2. checks the proof with idrup-check (tools/idrup-check, independent of CaDiCaL), which must
     print "s VERIFIED" and exit 0,
  3. checks with code/check_cuts.py that every clause added after the first solver call is
     the negation of a cycle whose length is not in the set,
and appends one line to LOG: "mask VERIFIED rounds cuts solve_s check_s" or "mask FAIL ...".
The proof files are deleted after each check. Masks already VERIFIED in LOG are skipped, so
the script can be restarted. WORKERS processes run in parallel (one core each).
"""
import os
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_cuts  # noqa: E402

ROOT = os.path.dirname(HERE)
SPOT = os.path.join(HERE, "idrup_spot")
CHECKER = os.path.join(ROOT, "tools", "idrup-check", "idrup-check")


def main():
    if len(sys.argv) != 6:
        sys.exit(__doc__)
    n, stats, tmp, log, workers = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
    unsat = []
    with open(stats) as fh:
        for line in fh:
            f = line.split()
            if len(f) >= 5 and f[1] == "0":
                unsat.append(int(f[0]))
    done = set()
    if os.path.exists(log):
        with open(log) as fh:
            for line in fh:
                f = line.split()
                if len(f) >= 2 and f[1] == "VERIFIED":
                    done.add(int(f[0]))
    todo = [m for m in unsat if m not in done]
    print(f"n={n}: {len(unsat)} unsat answers, {len(done)} already verified, {len(todo)} to do", flush=True)
    lock = threading.Lock()
    it = iter(todo)
    logf = open(log, "a")
    counts = {"ok": 0, "fail": 0}
    t0 = time.time()

    def worker(k):
        d = os.path.join(tmp, f"w{k}")
        os.makedirs(d, exist_ok=True)
        proc = subprocess.Popen(["nice", "-n", "10", SPOT, str(n), d], stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, text=True, bufsize=1)
        while True:
            with lock:
                m = next(it, None)
            if m is None:
                break
            proc.stdin.write(f"{m}\n")
            proc.stdin.flush()
            out = proc.stdout.readline().split()
            icnf, proof = os.path.join(d, f"{m}.icnf"), os.path.join(d, f"{m}.idrup")
            status = None
            if len(out) < 5 or int(out[0]) != m:
                status = f"{m} FAIL harness output {out}"
            elif out[1] != "0":
                status = f"{m} FAIL answer changed to realizable"
            else:
                c0 = time.time()
                r = subprocess.run(["nice", "-n", "10", CHECKER, "-q", icnf, proof], capture_output=True, text=True)
                csec = time.time() - c0
                if r.returncode != 0 or "s VERIFIED" not in r.stdout:
                    status = f"{m} FAIL idrup-check exit {r.returncode}: {(r.stdout + r.stderr).strip()[:200]}"
                else:
                    ok, msg = check_cuts.check(n, icnf)
                    if not ok:
                        status = f"{m} FAIL cuts: {msg}"
                    else:
                        status = f"{m} VERIFIED {out[2]} {out[3]} {out[4]} {csec:.3f}"
            for p in (icnf, proof):
                if os.path.exists(p):
                    os.remove(p)
            with lock:
                logf.write(status + "\n")
                logf.flush()
                counts["fail" if " FAIL " in status else "ok"] += 1
                tot = counts["ok"] + counts["fail"]
                if tot % 500 == 0:
                    print(f"{tot}/{len(todo)} done, {counts['fail']} failures, {time.time() - t0:.0f} s", flush=True)
        proc.stdin.close()
        proc.wait()

    threads = [threading.Thread(target=worker, args=(k,)) for k in range(workers)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    logf.close()
    print(f"finished: {counts['ok']} verified, {counts['fail']} failures, {time.time() - t0:.0f} s", flush=True)
    sys.exit(1 if counts["fail"] else 0)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Re-decide with Program A a list of sets that another program found not realizable.

Usage: python3 -I code/confirm_unsat.py N MASKS OUTLOG WORKERS [CHUNK]

MASKS is a text file whose lines start with a bitmask (bit L = length L); lines that are not
integers in the first field are ignored (so a log of the other program can be filtered with
awk first). For every mask not yet in OUTLOG the script runs Program A's decision procedure
(code/cyclesat in bench mode, one thread per worker, CHUNK masks per call, default 100) and
appends "mask realizable rounds cuts seconds" to OUTLOG. A set that Program A finds
realizable is a disagreement: it is listed at the end and the exit status is 1. The script
can be restarted; masks already in OUTLOG are skipped.
"""
import os
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROG = os.path.join(HERE, "cyclesat")


def main():
    if len(sys.argv) not in (5, 6):
        sys.exit(__doc__)
    n, src, out, workers = int(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4])
    chunk = int(sys.argv[5]) if len(sys.argv) == 6 else 100
    masks = []
    with open(src) as fh:
        for line in fh:
            f = line.split()
            if f and f[0].isdigit():
                m = int(f[0])
                if m >= 8 and m % 8 == 0 and m < (2 << n):
                    masks.append(m)
    if len(masks) != len(set(masks)):
        sys.exit("duplicate masks in input")
    done = {}
    if os.path.exists(out):
        with open(out) as fh:
            for line in fh:
                f = line.split()
                if len(f) == 5 and line.endswith("\n"):
                    done[int(f[0])] = int(f[1])
    todo = [m for m in masks if m not in done]
    print(f"n={n}: {len(masks)} sets, {len(done)} done before, {len(todo)} to do", flush=True)
    chunks = [todo[i:i + chunk] for i in range(0, len(todo), chunk)]
    lock = threading.Lock()
    it = iter(chunks)
    logf = open(out, "a")
    state = {"done": 0, "errors": 0}
    t0 = time.time()

    def worker():
        while True:
            with lock:
                c = next(it, None)
            if c is None:
                return
            r = subprocess.run(["nice", "-n", "10", PROG, str(n), str(n), "1", "-bench"],
                               input="\n".join(map(str, c)) + "\n", capture_output=True, text=True)
            lines = [l.split() for l in r.stdout.splitlines() if l and not l.startswith("total")]
            ok = r.returncode == 0 and [int(l[0]) for l in lines] == c
            with lock:
                if not ok:
                    state["errors"] += 1
                    print(f"chunk starting at {c[0]} failed (exit {r.returncode}): {r.stderr[:200]}", flush=True)
                    continue
                for l in lines:
                    logf.write(" ".join(l) + "\n")
                    done[int(l[0])] = int(l[1])
                logf.flush()
                state["done"] += len(c)
                print(f"{state['done']}/{len(todo)} done, {time.time() - t0:.0f} s", flush=True)

    threads = [threading.Thread(target=worker) for _ in range(workers)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    logf.close()
    missing = [m for m in masks if m not in done]
    realizable = [m for m in masks if done.get(m) == 1]
    print(f"decided {len(masks) - len(missing)} of {len(masks)}; realizable according to Program A: {len(realizable)}")
    if realizable:
        print("DISAGREEMENT on masks:", realizable[:50])
    if missing or state["errors"]:
        print(f"INCOMPLETE: {len(missing)} sets not decided")
    sys.exit(1 if realizable or missing or state["errors"] else 0)


if __name__ == "__main__":
    main()

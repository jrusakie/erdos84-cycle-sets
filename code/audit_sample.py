#!/usr/bin/env python3
"""Check all count records and, optionally, the release's proof sample."""

import argparse
from hashlib import sha256
import lzma
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from audit_icnf import inspect, require  # noqa: E402

ROOT = HERE.parent
DATA = ROOT / "data"


def sample(stats):
    # Split on Hamiltonicity and the number of SAT queries.
    groups = {}
    for line in stats.splitlines():
        m, flag, rounds, cuts, seconds = line.split()
        if flag != "0":
            continue
        r = int(rounds)
        key = (int(m) >> 17, 1 if r <= 20 else 2 if r <= 200 else 3)
        score = sha256(f"erdos-84/sample/17/{m}".encode("ascii")).digest()
        groups.setdefault(key, []).append((score, int(m), r, int(cuts)))
    return [min(groups[key])[1:] for key in sorted(groups)]


def unique(lines):
    out = {}
    for line in lines:
        cells = line.split()
        m = int(cells[0])
        require(m not in out, f"duplicate mask {m}")
        out[m] = cells[1:]
    return out


def words(path):
    return path.read_text(encoding="ascii").splitlines()


def check_records(n, previous_count, expected_count):
    stats_path = DATA / f"stats{n}_programA.txt"
    stats = unique(words(stats_path))
    known = set(range(0, 1 << (n+1), 8))
    negative = {m: (int(r), int(c)) for m, (flag, r, c, _) in stats.items() if flag == "0"}
    prior = set(unique(words(DATA / f"R{n-1}_programA.txt")))
    require(prior == set(unique(words(DATA / f"R{n-1}_programB.txt"))), "prior families disagree")
    require(len(prior) == previous_count and set(stats) == known-prior, "wrong candidate list")
    require(all(row[0] in ("0", "1") for row in stats.values()), "unknown A decision")
    b = {}
    for line in words(DATA / f"log{n}_programB.tsv"):
        if line.startswith("#"):
            continue
        order, m, _, decision, *_ = line.split()
        m = int(m)
        require(order == str(n) and m not in b, "unexpected or repeated B record")
        require(decision in ("SAT", "UNSAT", "UNION"), "unknown B decision")
        b[m] = decision
    require(set(b) == set(stats), "candidate lists disagree")
    require({m for m in b if b[m] == "UNSAT"} == set(negative), "negative lists disagree")
    for label in "AB":
        family = set(unique(words(DATA / f"R{n}_program{label}.txt")))
        require(family <= known and len(family) == expected_count, f"bad family {label}")
        require(set(negative) == known-family, f"not the complement of family {label}")
    checked = unique(words(DATA / f"checked{n}.tsv"))
    require(set(checked) == set(negative), "missing or extraneous decision")
    for m, (r, c) in negative.items():
        require(checked[m] == ["VERIFIED", str(r), str(c)], f"bad record {m}")
    print(f"Order {n} cross-check against both witness families")
    print(f"  {len(checked)} negatives, {sum(r for r, _ in negative.values())} SAT rounds, "
          f"{sum(c for _, c in negative.values())} cuts")
    return negative


def records():
    check_records(17, 5947, 11273)
    stats_path = DATA / "stats17_programA.txt"
    return sample(stats_path.read_text(encoding="ascii"))


def unpack(src, dest, expected):
    digest = sha256()
    with src.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024*1024), b""):
            digest.update(chunk)
    require(digest.hexdigest() == expected, f"digest mismatch for {src.name}")
    with lzma.open(src, "rb") as stream, dest.open("wb") as target:
        shutil.copyfileobj(stream, target)


def run(args):
    chosen = records()
    manifest = {}
    for line in words(DATA / "samples17.sha256"):
        digest, name = line.split()
        require(name not in manifest, "duplicate asset")
        manifest[name] = digest
    names = {f"{m}.{ext}.xz" for m, _, _ in chosen for ext in ("icnf", "idrup")}
    require(set(manifest) == names, "sample disagrees with public selection rule")
    print("Deterministic sample", [m for m, _, _ in chosen])
    if not args.assets:
        print("Records only. No proof files were checked. Use --assets and --checker for replay.")
        return
    require(args.checker and args.checker.is_file(), "provide an idrup-check executable")
    for m, rounds, cuts in chosen:
        with tempfile.TemporaryDirectory() as folder:
            icnf = Path(folder) / f"{m}.icnf"
            proof = Path(folder) / f"{m}.idrup"
            for dest in (icnf, proof):
                name = dest.name + ".xz"
                unpack(args.assets / name, dest, manifest[name])
            with icnf.open(encoding="ascii") as source:
                static, queries, added = inspect(source, 17, m)
            require((queries, added) == (rounds+1, cuts), f"transcript counts for {m}")
            checked = subprocess.run([args.checker.resolve(), "-q", icnf, proof],
                                     capture_output=True, text=True, check=True)
            require("s VERIFIED" in checked.stdout.splitlines(),
                    f"idrup-check failed to certify {m}")
            print(f"{m}: {static} static clauses, {queries} queries, {added} cuts, VERIFIED",
                  flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", type=Path, help="directory with the twelve .xz files")
    parser.add_argument("--checker", type=Path, help="path to the idrup-check executable")
    run(parser.parse_args())

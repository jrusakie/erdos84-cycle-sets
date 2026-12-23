"""Audit the order-18 decision records and optionally replay the archived examples."""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_sample import DATA, check_records, inspect, require, unpack, words  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, help="path to the idrup-check executable")
    args = parser.parse_args()
    negative = check_records(18, 11273, 21342)
    if not args.checker:
        print("Records only. Pass --checker to replay the three archived proof pairs.")
        return
    require(args.checker.is_file(), "missing proof checker")
    manifest = {}
    for line in words(DATA / "SHA256SUMS"):
        digest, name = line.split()
        require(name not in manifest, "duplicate checksum entry")
        manifest[name] = digest
    for m in (475576, 475584, 475592):
        rounds, cuts = negative[m]
        with tempfile.TemporaryDirectory() as folder:
            icnf = Path(folder) / f"{m}.icnf"
            proof = Path(folder) / f"{m}.idrup"
            for dest in (icnf, proof):
                name = f"proofs18/{dest.name}.xz"
                unpack(DATA / name, dest, manifest[name])
            with icnf.open(encoding="ascii") as source:
                static, queries, added = inspect(source, 18, m)
            require((queries, added) == (rounds+1, cuts), f"transcript counts for {m}")
            checked = subprocess.run([args.checker.resolve(), "-q", icnf, proof],
                                     capture_output=True, text=True, check=True)
            require("s VERIFIED" in checked.stdout.splitlines(),
                    f"idrup-check failed to certify {m}")
            print(f"{m}: {static} static clauses, {queries} queries, {added} cuts, VERIFIED",
                  flush=True)


if __name__ == "__main__":
    main()

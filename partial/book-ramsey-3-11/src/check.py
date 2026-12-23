"""Check every certificate with drat-trim.

Each CNF is regenerated from encode.py, its SHA-256 compared with the ledger, and
the saved DRAT proof is checked against it.  Writes results/check.csv.
The set of branches is recomputed, so a branch missing from the ledger fails the run.
"""
import csv
import hashlib
import os
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from branches import branches, name
from encode import encode

ROOT = Path(__file__).resolve().parent.parent
CHECKER = str(ROOT / "third_party" / "drat-trim" / "drat-trim.exe")


def one(job):
    (D, comps), want = job
    tag = name(D, comps)
    cnf = ROOT / "work" / f"{tag}.cnf"
    data = encode(D, comps)[0].dimacs().encode()
    if hashlib.sha256(data).hexdigest() != want:
        return tag, "CNF-HASH-MISMATCH", 0.0
    cnf.write_bytes(data)
    t = time.time()
    r = subprocess.run([CHECKER, str(cnf), str(ROOT / "proofs" / f"{tag}.drat")],
                       capture_output=True, text=True, errors="replace")
    cnf.unlink()
    ok = r.returncode == 0 and "s VERIFIED" in r.stdout.splitlines()
    return tag, "VERIFIED" if ok else "FAILED", time.time() - t


def main():
    ledger = {r["branch"]: r for r in csv.DictReader((ROOT / "results" / "ledger.csv").open())}
    expected = list(branches())
    missing = [name(*b) for b in expected if ledger.get(name(*b), {}).get("status") != "UNSAT"]
    assert not missing, f"branches without an UNSAT result: {missing[:10]}"
    jobs = [(b, ledger[name(*b)]["cnf_sha256"]) for b in expected]
    t = time.time()
    with ProcessPoolExecutor(os.cpu_count()) as pool:
        rows = list(pool.map(one, jobs))
    with (ROOT / "results" / "check.csv").open("w", newline="") as out:
        w = csv.writer(out)
        w.writerow(["branch", "drat_trim", "seconds"])
        w.writerows((a, b, f"{c:.2f}") for a, b, c in rows)
    bad = [r for r in rows if r[1] != "VERIFIED"]
    print(f"{len(rows) - len(bad)}/{len(rows)} verified in {time.time() - t:.0f}s")
    for r in bad[:20]:
        print(r)
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()

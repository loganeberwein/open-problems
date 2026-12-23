"""Solve every branch at order 28 with CaDiCaL, one process per logical core.

Writes proofs/<branch>.drat (binary DRAT) and results/ledger.csv.  The CNF files
are not kept: src/encode.py regenerates them byte for byte, and the ledger stores
their SHA-256.  Set CADICAL to use a different binary.

    python run.py            # all branches, resumes where it stopped
    python run.py d15_       # only branches whose name starts with d15_
"""
import csv
import hashlib
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

from branches import branches, name
from encode import encode

ROOT = Path(__file__).resolve().parent.parent
CADICAL = os.environ.get("CADICAL") or str(
    Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.1/bin/cadical.exe")


def one(job):
    D, comps = job
    tag = name(D, comps)
    cnf = ROOT / "work" / f"{tag}.cnf"
    proof = ROOT / "proofs" / f"{tag}.drat"
    f, _ = encode(D, comps)
    data = f.dimacs().encode()
    cnf.write_bytes(data)
    t = time.time()
    r = subprocess.run([CADICAL, "-q", str(cnf), str(proof)], capture_output=True, text=True)
    secs = time.time() - t
    status = {10: "SAT", 20: "UNSAT"}.get(r.returncode, f"ERROR{r.returncode}")
    if status == "SAT":
        (ROOT / "results" / f"{tag}.model").write_text(r.stdout)
    else:
        cnf.unlink()
    return [tag, D, f.nv, len(f.cl), status, f"{secs:.2f}", proof.stat().st_size,
            hashlib.sha256(data).hexdigest()]


def main():
    prefix = sys.argv[1] if len(sys.argv) > 1 else ""
    for d in ("work", "proofs", "results"):
        (ROOT / d).mkdir(exist_ok=True)
    ledger = ROOT / "results" / "ledger.csv"
    done = set()
    if ledger.exists():
        done = {r["branch"] for r in csv.DictReader(ledger.open()) if r["status"] == "UNSAT"}
    else:
        ledger.write_text("branch,max_degree,vars,clauses,status,seconds,proof_bytes,cnf_sha256\n")
    jobs = [b for b in branches() if name(*b).startswith(prefix) and name(*b) not in done]
    print(len(jobs), "branches to solve on", os.cpu_count(), "workers", flush=True)
    t, n = time.time(), 0
    with ProcessPoolExecutor(os.cpu_count()) as pool, ledger.open("a", newline="") as out:
        w = csv.writer(out)
        for fut in as_completed([pool.submit(one, j) for j in jobs]):
            row = fut.result()
            w.writerow(row)
            out.flush()
            n += 1
            if row[4] != "UNSAT" or n % 50 == 0:
                print(n, row[0], row[4], row[5], f"elapsed {time.time() - t:.0f}s", flush=True)
    print(f"finished {n} in {time.time() - t:.0f}s")


if __name__ == "__main__":
    main()

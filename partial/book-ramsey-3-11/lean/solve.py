"""Solve cnf/d*.cnf (written by Gen.lean): LRAT certificates for Lean, DRAT for drat-trim."""
import os, subprocess, time, csv, hashlib
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CADICAL = os.environ.get("CADICAL", os.path.expanduser(
    "~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/cadical.exe"))
DRATTRIM = os.path.join(ROOT, "third_party", "drat-trim", "drat-trim.exe")
os.chdir(HERE)
os.makedirs("certs", exist_ok=True); os.makedirs("drat", exist_ok=True)

def sh(*a):
    t = time.time(); r = subprocess.run(a, capture_output=True, text=True)
    return r, time.time() - t

def one(D):
    cnf, lrat, drat = f"cnf/d{D}.cnf", f"certs/d{D}.lrat", f"drat/d{D}.drat"
    a, ta = sh(CADICAL, "-q", "-n", "--unsat", "--lrat", cnf, lrat)
    b, tb = sh(CADICAL, "-q", "-n", cnf, drat)
    c, tc = sh(DRATTRIM, cnf, drat)
    ok = a.returncode == 20 and b.returncode == 20 and "s VERIFIED" in c.stdout
    return (D, a.returncode, b.returncode, "VERIFIED" if "s VERIFIED" in c.stdout else "FAIL",
            round(ta, 2), round(tb, 2), round(tc, 2), os.path.getsize(lrat), os.path.getsize(drat),
            hashlib.sha256(open(cnf, "rb").read()).hexdigest()), ok

with ThreadPoolExecutor(os.cpu_count()) as ex:
    res = list(ex.map(one, range(28)))
with open("certificates.csv", "w", newline="") as f:
    w = csv.writer(f)
    w.writerow("max_degree lrat_exit drat_exit drat_trim lrat_s drat_s check_s lrat_bytes drat_bytes cnf_sha256".split())
    w.writerows(r for r, _ in res)
for r, _ in res:
    print(*r[:9])
print("ALL OK" if all(ok for _, ok in res) else "FAILURES")

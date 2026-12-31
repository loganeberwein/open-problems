# Written proofs, for an independent referee

**Nothing in this folder has been refereed.** Only what is named as a Lean theorem is machine-checked. The rest is a written argument that may contain errors, and it is not a result of the repository until it is checked.

| File | What it argues | Lean |
|---|---|---|
| [T3-ALL-M-PROOF.md](T3-ALL-M-PROOF.md) | BKT(r,m) graphs with at most three deficient vertices have a K_r-factor, for m ≥ 6 | no |
| [T3-M5-PROOF.md](T3-M5-PROOF.md) | the same for m = 5 (uses two finite computations) | no |
| [M4-ALL-R-PROOF.md](M4-ALL-R-PROOF.md) | BKT(r,4) for every r | `CliqueFactors.Cert.rootedFour`, `CliqueFactors.Cert.bkt_four` |
| [UNIFORM-M.md](UNIFORM-M.md) | for all m ≥ 5: a = 1 is impossible (U1); partial results for a = m−2 and general a, b | U1 only: `CliqueFactors.AllM.a_one_impossible`, conditional on BKT(·,m−1), BKT(·,m−2) and the rooted statement at r−1; the rest no |
| [M5-ALL-R-PROOF.md](M5-ALL-R-PROOF.md) | the m = 5 case (uses finite computations) | no |
| [M6-REDUCTION.md](M6-REDUCTION.md) | m = 6: reduction, a = 4 (with certificates) and a = 1; a = 2, 3 open | no |
| [T4-REQUIREMENTS.md](T4-REQUIREMENTS.md) | reduction theorems and what is still required | no |
| [T3-NOTES.md](T3-NOTES.md) | reduction to the rooted statement, Lemma K, status of the three-vertex case | partly |

For r = 3 the statements are due to Li and Zhang, arXiv:2612.07708.

`table_check.py` checks the vertex-type table of section 4 of `T3-M5-PROOF.md`; `table_check.out` is its recorded output. Run it from this folder with `python table_check.py 12`. It reads `acc5.py`, which imports `rooted.py`; `types5.py` holds the rows it transcribes. Parts 1 and 2 use only the standard library. Part 3 needs `python-sat`.

`search/` holds the programs and logs behind the documents, exactly as received. The files directly in it and `search/v7gen/` are from the version-9 package (`search/cntm.py` enumerates the m = 6 patterns, `search/v7gen/` is the certificate generator). `search/early/` and `search/v6/` to `search/v10/` are from the version-10 package; `README-V10.md` is its cover note and `CERTIFICATES-V8.md` describes the certificates. CNF and LRAT files are not included, so some programs expect files that are not here.

`referee/m6-referee-checks-v3/` and `referee/m5-m6-referee-v4/` hold programs of outside checks of parts of the m = 5 and m = 6 lemmas. All of this is unrefereed; `README-V9.md` is the cover note of the earlier package.

# Written proofs, for an independent referee

**Nothing in this folder has been refereed.** Only what is named as a Lean theorem is machine-checked. The rest is a written argument that may contain errors, and it is not a result of the repository until it is checked.

| File | What it argues | Lean |
|---|---|---|
| [T3-ALL-M-PROOF.md](T3-ALL-M-PROOF.md) | BKT(r,m) graphs with at most three deficient vertices have a K_r-factor, for m ≥ 6 | no |
| [T3-M5-PROOF.md](T3-M5-PROOF.md) | the same for m = 5 (uses two finite computations) | no |
| [M4-ALL-R-PROOF.md](M4-ALL-R-PROOF.md) | BKT(r,4) for every r | `CliqueFactors.Cert.rootedFour`, `CliqueFactors.Cert.bkt_four` |
| [T3-NOTES.md](T3-NOTES.md) | reduction to the rooted statement, Lemma K, status of the three-vertex case | partly |

For r = 3 the statements are due to Li and Zhang, arXiv:2612.07708.

`table_check.py` checks the vertex-type table of section 4 of `T3-M5-PROOF.md`; `table_check.out` is its recorded output. Run it from this folder with `python table_check.py 12`. It reads `acc5.py`, which imports `rooted.py`; `types5.py` holds the rows it transcribes. Parts 1 and 2 use only the standard library. Part 3 needs `python-sat`.

The notes also mention other search scripts and certificates (for example `search/counts6.py`, `lemmaS.py`) that are not in this folder.

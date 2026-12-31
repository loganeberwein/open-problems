# bkt-package-v10
- `UNIFORM-M.md`: new U4 (goodness for every a), U5 (clique gap for 2 ≤ a < b), U6 (induction with Rooted_{m−1}). U1–U3 unchanged.
- `M6-REDUCTION.md`: the referee's additions to 1.1, 1.2, 1.3, 1.5 and the general Lemma K for high partners. `M5-ALL-R-PROOF.md`: structure count resolved, `ta11.py`.
- `search/`: every script and data file that the notes name. One folder per round, because modules with the same name differ between rounds:
  `early/` (m ≤ 5, three deficient vertices), `v6/`, `v7/` (generator and certificates of (4,5)), `v8/` (`runb1.py`, `pat.py`, `cntm.py`, m = 6, a = 4), `v9/`, `v10/`.
  Run `search/setup.sh` once, then every script from inside its own folder. For proofs set CADICAL and LRAT_TOOLS (see `setup.sh`); this replaces hard-coded paths in `cert.py`, `ext.py`, `lrat2.py`, the only change to old scripts.
- Where to find: `runb1.py`, `ctlpat.py` in v8; `b1cnt.py`, `certall.py`, `ctlB.py`, `validcl.py`, `ta8.py`, `sound3.py`, `sound9.py`, `q2c.py`, `lratchk2.cpp`, `l9.txt`, `cert_*.jsonl` in v7; `gap.py` in v6; `b1_*.jsonl`, `s3_*.jsonl` in v8.
- Tested from the package alone: `runb1.py 6 count` (2,061 patterns) and all 83 patterns for m = 5 (accepted by lrat-check and cake_lpr). The other old scripts were not rerun. `types5_z3.py` needs z3.
- Not here: `ta9_tight.py` (the referee's program) and the 28 GB of LRAT proofs.
Not refereed: U1–U6. Nothing pushed; `T3-ALL-M-PROOF.md` and `lean/` untouched.

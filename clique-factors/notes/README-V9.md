# bkt-package-v9
- `UNIFORM-M.md` (new): U1 a = 1 is impossible for all m ≥ 5; U2 a = m−2 needs at least 3 high vertices in X_0; U3 the exchange rules with parameters a, b.
- `M5-ALL-R-PROOF.md`: referee's repairs of outlet, Lemma K, (R4), (R6); a = 2 now gives r ≤ 4; §6a: what is left of the finite part. Labels unchanged.
- `M6-REDUCTION.md`: repaired 2.6, r ≤ (m²−5m+8)/2. `T4-REQUIREMENTS.md`: repaired Q2a.
- `search/v7gen/`: the generator behind the v7 certificates, unchanged (SHA-256 in the reply). `search/ta10.py`: the referee's lines (i)-(vii). `search/a2full.py`: full neighbourhood types.
- Control m = 6, a = 1: r = 2 all 283 placements UNSAT; r = 3, 4, 5: 38 of 39, 23 of 30, 15 of 24 sampled placements UNSAT, the rest undecided; r = 6, 7, 8: nothing decided (40 samples). No counterexample.
- v8 certificates (`s3_*.jsonl`, `b1_*.jsonl`) are in bkt-package-v8.zip.
Not refereed: UNIFORM-M.md. Nothing in Lean, nothing pushed; `T3-ALL-M-PROOF.md` and `lean/` untouched.

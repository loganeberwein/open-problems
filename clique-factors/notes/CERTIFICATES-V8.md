# Certificates, v8

## Standard checkers
`lrat-check` (drat-trim, commit 2e3b2dc) and `cake_lpr` (commit 2f20b14, verified in HOL4/CakeML).
- v7 proofs, unchanged encoding, untrimmed: **all 1,136 proofs for r = 2,3,4 (all 408 for (4,5))**, and a random sample of 65 of the 396 others (25 with r = 5, a = 3; 36 with a = 2, including r = 8; 4 with r = 6, 7, a = 3). Both checkers accept all of them, untrimmed and trimmed.
- every v8 certificate below: both checkers accept.
- control: a proof with one hint removed, one flipped CNF literal, or the last step cut is rejected by cake_lpr and by `lratchk2`.

## Hint counts
Trimming: `lrattrim.cpp` (backward, keeps only hints used).
| set | cases | raw hints | trimmed hints | trimmed, at 65 µs |
|---|---|---|---|---|
| v7, (4,5) only | 408 | 377,427,422 | 290,696,319 | 5.2 h |
| v7, all | 1,532 | about 1.0·10⁹ (extrapolated) | about 0.75·10⁹ (extrapolated) | about 13 h |
| **v8, all of m = 5** | **1,224** | | **28,294,618** | **31 min** |
| of these for (4,5) | 320 | | 6,661,912 | 7 min |
| v8, m = 6, a = 4 | 3,996 | | 109,309,572 | 2.0 h |

v8 for m = 5, by part: a = 3, all r: 83 cases, 275,610. a = 2, r ≥ 5: 215, 20,459,375 (largest 1,596,545). a = 2, r = 3,4: 630, 5,044,485. a = 1, r = 4: 11, 2,078,873. a = 1, r = 3: 86, 382,445. r = 2, a = 1,2: 199, 53,830. In total 1,337,331 steps and 943,560 core clauses.

## What made the proofs smaller
1. More symmetry breaking alone (rows and columns of the X_0–V_i matrix): almost nothing.
2. Proved facts about the state as clauses (section 2.1 for a = 3; (R2), (R3), (R5) for a = 2; 0.2, 1.1, 1.3 for a = 1): factor 10–40.
3. Only the cases the written sections leave (a = 1, r = 4: 11 placements instead of 88).
4. a = 3: the partner pattern from the count fixes all edges between X_0 and the V_i.
5. a = 2: B is completely labelled, so V and W are sorted by the adjacency to all of B; degree bounds by sequential counters.

**Price.** v7's r = 4 row used no written section except Theorem R′. The v8 certificates use sections 1–3 also at r ≤ 4, and their CNFs contain the facts as clauses. In Lean these facts have to be proved for the state; they are the statements that sections 1–3 need anyway. For (4,5) without these sections the 408 v7 proofs remain valid.

## Files
`suite3.py r4a1 r34a2 a2 r3a1 r2` and `runb1.py 5` repeat m = 5 (about 30 min, two cores), `runb1.py 6` repeats m = 6, a = 4 (about 50 min). Results with SHA-256 of the core CNFs: `s3_*.jsonl`, `b1_m5.jsonl`, `b1_m6.jsonl`; v7 recheck: `ext_r234.jsonl`, `ext_smp.jsonl`. The paths of CaDiCaL and of the two checkers are set in `cert.py` and `ext.py`.

## Control of the new encoding, a = 2
`ctlB.py` with facts and new sorting: of 380 states of genuine counterexamples for raised bounds, 379 are accepted. The remaining one is excluded by the clause "there is a better state", rightly: `rej.py` enumerates all states of such graphs and finds heavier ones.

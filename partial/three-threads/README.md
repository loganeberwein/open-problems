# three-threads

Stembridge immanants, long cycles, natural descents, balanced arrays. The paper is `paper/three-threads.pdf` (source `.tex`).
Labels in the paper: **[Proved]** full argument given; **[Computed]** checked only in the stated range; **[Conjecture]** unproved.
Nothing here is refereed.

## Status of the main statements

| Paper | Statement | Label | Machine check |
|---|---|---|---|
| 1.2-1.9 | toggle, drift identity, localization, injection for (kb,b,...,b) and two rows | Proved | statements only (`lean/StembridgeStatements.lean`) |
| 1.10 | drift d >= 0 for every shape | Conjecture | - |
| 2.1 | all D(n,k), D(n+1,k') interlace strictly, n >= 128 | Proved (constants by ball arithmetic) | `scripts/const2.py` |
| 2.1 | same, 6 <= n <= 127 | Computed (exact integers) | all sign tests kernel-checked, `lean-cert/kernel_check.log` |
| 3.3 | box lemma | Proved | - |
| 3.5 | N_lambda real-rooted, at most 3 rows or columns | Proved | algebra: `lean/ThreeRow.lean` |
| 3.6 | N_lambda real-rooted, (a,b,c,1) and transposes | Proved | algebra: `lean/FourRowOne.lean` |
| 3.7 | N_lambda real-rooted, (a,b,c,2) and transposes | Proved | algebra: `lean/FourRowTwo.lean`; 14 small shapes by exact Sturm counts, `scripts/four2_verify.py` |
| 3.8 | N_lambda real-rooted, four rows with l4 >= 3 and l1 >= l3 + 2 l4 | Proved | `scripts/four_general_verify.py` (exact integers), not in Lean; coefficients in `paper/four-row-coefficients.txt` |
| 3.9 | every straight shape lies in a box | Conjecture | - |
| 4.1, 4.2 | balanced arrays, sums of parallel extensions of uniform matroids | Proved | - |
| 4.3, 4.4 | "contraction interleaves deletion" forces the Rayleigh inequality; false for S8 (rank 4) | Proved | `scripts/s8_final.py` |
| 4.5 | Rayleigh inequality for independent sets, rank <= 3 (known) | Proved | `scripts/ray3_steps.py` |
| 4.6 | "contraction interleaves deletion" in rank <= 3 | Conjecture | - |

## The 1,332,972 sign tests

```
cd lean-cert
python3 sep_verify.py                                  # standard library only; recomputes every row and every sign (about 4 min)
python3 make_cert.py separators.json . 6 127           # rebuilds rows.json.gz, sign_tests.tsv.gz, Cert/N006..N127.lean
LEAN=/path/to/lean-4.36.0/bin/lean ./check_all.sh 6 127 2   # Lean kernel, last number = parallel jobs (about 1 GB each; about 2.5 h in total on 2 cores)
```

30,988 of the tests are repeats (the rows k = floor(n/2)+1 and k = n are equal), so 1,301,984 are different.

## Certificate format

- `rows.json.gz`: `{"n": {"k": [c_d, ..., c_0]}}`, the integer coefficients of D(n,k)/t, highest degree first.
- `sign_tests.tsv.gz`: one line per test, `n role k i A e sign`. The test says that the integer
  `sum_j c_j (-A)^j 2^(e(d-j))`, which is `2^(e d) p(-A/2^e)`, has the given sign. `role` is `lower` for D(n,k), `upper` for D(n+1,k).
- `SignCert.lean`: the checker, natural-number arithmetic only, with the soundness theorems `signOK_pos` and `signOK_neg`.
- `Cert/N###.lean`: one theorem per row by `decide +kernel`, joined in `cert : Certified n seps [...] [...]`.

Not formalized: that the listed rows are the descent polynomials, and the intermediate value step from signs to interlacing.

## Lean files

Lean 4.36.0 core, no Mathlib: `ThreeRow.lean`, `FourRowOne.lean` (about 5 min), `FourRowTwo.lean` (about 7 min), `StembridgeStatements.lean`, `lean-cert/`.
`MathlibStatements.lean` holds target statements with `sorry` for Mathlib and has NOT been compiled.

## Other computations

`cd scripts && ./run_all.sh` rebuilds everything in `logs/`. Each log starts with its command and ends with exit code and time.
Needs g++, python3, python-flint, sympy, numpy, scipy.

The 122 generated files `Cert/N*.lean` are in the separate archive `three-threads-certificates.zip`; unpack it inside `lean-cert/`, or rebuild them with `make_cert.py`.

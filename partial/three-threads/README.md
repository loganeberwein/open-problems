# three-threads, version 7 (30 December 2026)

Changes since version 6:
* Proved: (a,a,b), corner in row 2, every b (Theorem 3.30). One identity, equation (15), with a product containing the factor m works for all t < 0; no separate argument near t = 0. So all three-row shapes with two corners are done.
* Proved: removing any corner interlaces for all near-rectangles (a,b^K), (a^K,b) and transposes, any number of rows (Theorem 3.32), by a ratio criterion (Lemma 3.31). The text before Theorem 3.32 says where the middle products enter for four rows.
* Orders of the corners: compatible pieces have |tX'/X - tY'/Y| <= 1 for all t > 0 (Proposition 3.33, Proved). The order with the least gap is good for every shape tested (Computed); the height rule fails exactly where this gap was not visible to it. The gap condition is necessary, not sufficient (Computed).
* Lean: `lean/NearRectangles.lean`, written for Lean 4.37.1. Not formalized: the determinant evaluations for general K, two 3F2 transformations, and every interlacing argument.

Lean and Mathlib versions: every file listed in `lean/build.sh` and all 199 files in `lean/five_rows/` compile unchanged with Lean 4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36), logs `lean_files_4.37.1.log` and `lean_five_rows_4.37.1.log`. They use the core library only and do not import Mathlib. The long-cycle certificates in `lean-cert/` were checked with 4.36.0 only. `MathlibStatements.lean` holds statements only (with sorry) and has not been compiled.

Version 6, changes since version 5 (Sections 3.13 to 3.15):
* Proved: for three rows with two corners, removing a corner interlaces in three of the four cases: both corners of (a,b,b), and row 3 of (a,a,b); also row 2 of (a,a,1). It follows from four explicit identities (Theorem 3.29), without induction.
* Open: row 2 of (a,a,b), b >= 2. Proved only at zeros with |t| >= 4/(a s(s-1)), s = a-b. Computed: all 280 shapes with at most 60 cells interlace.
* Negative: no quadratic (determinant) relation among K, A, B with coefficients of degree <= 2 in t.
* Orders of the corners: removing in order of decreasing height i+j is right for all 4,962 shapes tested with 3 or 4 corners (size <= 24 and <= 23), but fails first at (9,6,5,5) and (8,6,4,3,3). No exact rule for four or more corners.
* Literature: what the Neggers-Stanley results give for natural descents (Section 3.15). A naturally labelled Ferrers poset is graded only if all corners have the same height.
* Lean: `lean/ThreeRowCorners.lean` (the four identities, for all integers b, s, m).

Lean and Mathlib versions: see version 7 above. In this repository, `BoxLemma.lean`, `Shapes.lean`, `ThreeRows.lean`, `ChainBox.lean` and `MathlibStatements.lean` also compile with Lean 4.37.1 and Mathlib v4.37.1.

**Not yet compiled, not counted as proved.** `lean/Lemma31.lean` (Lemma 3.1 with multiplicities, the
interleaving part of Theorem 3.3), `lean/Columns.lean` and `lean/Determinant.lean` (Theorem 3.5 for
columns, through the determinant formula) have never been compiled. `lean/BoxLemma.lean` has since been
refactored and the new version is not compiled either; statements above and in the table that cite
`BoxLemma.lean` refer to its version at commit `0908d77`.

Version 5, changes since version 4 (Sections 3.11 and 3.12):
* Proved: for hooks, -Q is an explicit count of pairs of semistandard tableaux with at most two columns (Theorem 3.21). Proved: removing a corner interlaces for hooks and for two rows or columns (Theorem 3.22; for hooks this also follows from Braenden 2004). Proved: (KH-AB)/(1-t)^(2n+4) has nonnegative coefficients for every finite poset (Proposition 3.24).
* Not proved: -Q >= 0 coefficientwise for a general two-corner shape, including two rows (Conjecture 3.25; computed). The interlacing step for two corners beyond hooks and two rows, and for three or more corners.
* Negative: the refined polynomials (largest entry in a given corner) are not pairwise compatible, first at (4,3,1) (Proposition 3.26). Nonnegative coefficients of -Q hold for all posets tested, so they cannot be what forces real zeros.
* New conjecture 3.27: a suitable order of the corners makes the pieces compatible.
* Lean: `lean/TwoCorner.lean` (algebra of Theorem 3.22). The analytic part of the proof is not formalized.

Version 4, changes since version 3:
* All numbers of rows (Sections 3.8 to 3.10, `scripts/all_rows/`): real-rootedness for arithmetic progressions l_i = l + delta(k-i) and for near-rectangles (a,b^(k-1)), (a^(k-1),b) and their transposes, for every k; a lower bound that shows where formulas with bounded and long elements only must fail; the window family with exact certificates for six and seven rows; the corner conjecture, which does not mention rows.
* Five rows: 77 of 84 types complete, 428 cells, 105 open cells. Correction: version 3 said "most shapes with five rows". That is wrong when shapes are counted: the open cells contain 48.6% of the shapes with l1 <= 30 and 93.6% for l1 <= 200 (`open_share.py`).
* Lean: 199 cell files, and both near-rectangle identities for five rows (`NearRectangle5.lean`).

Version 3 brought the first five-row results. Changes since version 2: five rows. 76 of the 84 types of five-row shapes are proved completely, the other 8 types outside 71 listed open cells (Theorem 3.12). New: `scripts/five_rows/` (search, exact replay, independent check, data), `lean/five_rows/` (checker PolyCheck5 with soundness theorem, 179 certificate files). Correction: the floating-point sentence after Conjecture 3.10 of version 2 ("22 of 24 with one interior point") rested on solver tolerance and is withdrawn. The long-cycle certificates are unchanged (three-threads-certificates-v1.zip).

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
| 3.1, 3.2 | multiplying the values by m+a; raising an element | Proved | `lean/BoxLemma.lean` (`step_good`, `step_mono`, `raise_interlace`; 3.1 for polynomials with distinct zeros, which covers every use) |
| 3.3 | box lemma | Proved | `lean/BoxLemma.lean` (`NaturalDescents.box`: nonnegative combinations have only real zeros, real multisets; the interleaving of the combination with W_β0 is not stated in Lean) |
| 3.5 | N_lambda real-rooted, at most 3 rows or columns | Proved | `lean/ThreeRows.lean` (`NaturalDescents.three_rows`: at most 3 rows, for N_lambda defined as the numerator of the determinant formula for Omega; that the determinant counts tableaux, and the transposes, are not in Lean); algebra of the main case: `lean/ThreeRow.lean` |
| 3.6 | N_lambda real-rooted, (a,b,c,1) and transposes | Proved | algebra: `lean/FourRowOne.lean` |
| 3.7 | N_lambda real-rooted, (a,b,c,2) and transposes | Proved | algebra: `lean/FourRowTwo.lean`; 14 small shapes by exact Sturm counts, `scripts/four2_verify.py` |
| 3.8 | N_lambda real-rooted, every shape with at most 4 rows or columns | Proved | algebra: `FourRowChain`, `FourRowSigns`, `FourRowWide`, `FourRowFamilies` (+ `PolyCheck`); 5 shapes by exact Sturm counts; independent check `scripts/four_all_verify.py` |
| 3.9 | box condition for the chain with a real interior point | Proved | `lean/ChainBox.lean` (`chain_box`) |
| 3.10 | every straight shape lies in a box | Conjecture | - |
| 3.11, 3.12 | certificate lemma; N_lambda real-rooted for five rows (or columns), cases (a)-(d) and all cells listed in `five-row-cells.json` | Proved (computer-assisted, exact) | `scripts/five_rows/replay5.py`, independent `check5.py`; identities and signs for 199 of 428 cells in Lean (`lean/five_rows`) |
| 3.12 | the 105 open cells of five-row shapes | open; 1,013 shapes tested | `scripts/five_rows/open_sample.py` |
| 3.14 | arithmetic progressions, any k | Proved (product formula is known) | `scripts/all_rows/uniform_check.py`, `misc_check.py` |
| 3.15 | near-rectangles, any k | Proved | `uniform_check.py` (k <= 9); Lean for k = 5 |
| 3.16, 3.17 | lower bound for interior elements; box condition of the window family, any k | Proved | - |
| 3.18 | 59 gap patterns with six rows, 18 with seven rows, all large l | Proved (exact certificates) | `cert.py`, `c6.json`, `c7.json`, `vwin.py` |
| 3.19 | corner conjecture | Conjecture; Computed for size <= 26 (deletion <= 33) and random shapes up to size 70 | `corner_all.py`, `hx.py`, `hp.py`, `skew.py` |
| 3.20 | reduction of the induction step to one inequality | Proved | `qpairs.py`, `misc_check.py` for the computed remarks |
| 3.21 | -Q for hooks = pairs of tableaux with at most two columns | Proved | `hooks.py` (p, q <= 10) |
| 3.22, 3.23 | removing a corner interlaces: hooks, two rows, two columns | Proved | algebra: `lean/TwoCorner.lean`; `check_two_hook.py`, `tworow.py`, `hooksign.py` |
| 3.24 | (KH-AB)/(1-t)^(2n+4) >= 0 for every poset | Proved | symmetrization step: `TwoCorner.lean` |
| 3.25 | KH-AB >= 0 coefficientwise for every poset | Conjecture; Computed: all posets with <= 4 elements, 5,100 random cases with 5 to 9 | `posets.py` |
| 3.26 | refined polynomials are not always compatible | Proved (example (4,3,1)) | `compat.py` |
| 3.27 | some corner order gives compatible pieces | Conjecture; Computed: size <= 17 (3 corners, monotone orders: size <= 32) | `order.py`, `order3.py`, `mono.py`, `someorder.py` |
| 3.28 | extreme products P, R on both sides of N_lambda | Proved | - |
| 3.29 | four identities for (1-t) N_{lambda-c} | Proved | `lean/ThreeRowCorners.lean`; `check_identities.py` (446 shapes, <= 44 cells) |
| 3.30 | removing a corner interlaces: all three-row shapes with two corners | Proved | algebra: `ThreeRowCorners.lean`, `NearRectangles.lean`; `check_row2.py` |
| 3.31, 3.32 | ratio criterion; near-rectangles with any number of rows | Proved | algebra partly in `NearRectangles.lean`; `recur.py`, `rowKproof.py` |
| 3.33 | compatible implies gap <= 1 | Proved | - |
| 3.34 | some order has gap <= 1 and is good | Conjecture; least-gap rule Computed | `spread2.py`, `spread3.py`, `gapexact.py` |
| 3.15 (section) | rules for the order of the corners | Computed | `stair.py`, `rules.py`, `rules2.py`, `firstfail.py`, `mono3.py` |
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

Lean 4.37.1 core, no Mathlib: `cd lean && LEAN=/path/to/lean ./build.sh` compiles all files (about 5 minutes), log in `logs/lean_files_4.37.1.log`. The four `FourRow{Chain,Signs,Wide,Families}` files import `PolyCheck` and are generated by `scripts/gen_lean_four_rows.py`.
`MathlibStatements.lean` holds the remaining target statements with `sorry`; they are not results (in this repository it does compile, against Mathlib v4.37.1). `BoxLemma.lean` and `ThreeRows.lean` (which imports `Shapes`, `ThreeRow`, `BoxLemma`) have no `sorry` and print their axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Five rows

```
cd scripts/five_rows
python3 replay5.py 2                       # exact polynomial proof of every cell (about 30 min on one core)
python3 check5.py 8 five-row-cells.json    # independent: coverage identity, 3,424 random shapes, 31 single shapes
python3 onerow.py                          # shapes with l2 <= 3, all l1
python3 lean5.py five-row-cells.json ../../lean/five_rows 6000 4 45   # writes the Lean certificates
python3 fresh5.py 550 1                    # continues the search on the open cells (state in state/), then collectn.py rewrites the json
cd ../../lean/five_rows && cp ../PolyCheck.lean . && LEAN=/path/to/lean-4.37.1/bin/lean ./build5.sh 2   # about 12 min on one core
```
Format of `five-row-cells.json`: `cell` = five rows [c0,c1,...] meaning l_i = c0 + c1 x_1 + ...; `forced`, `base`, `terms` = elements, an integer, ["L",i,s] for l_(i+1)+s, or "p","q" with `par` = [i,j,k,e,c] meaning c + k l_(j+1)/(l_(i+1)-l_(j+1)+e). `open` = cells without a proof.
Not in Lean (for the five-row theorem): the application of the box lemma, the box conditions (ii), (iii), coverage, Sturm counts, and 229 cells (too large for the present limits or with more than four variables).

## All rows

```
cd scripts/all_rows
python3 uniform_check.py          # theorems for all k, tested exactly for k <= 9
python3 misc_check.py             # cell product, forced powers, two-corner inequality
python3 corner_all.py 21          # corner conjecture, all shapes up to size 21
python3 hx.py 22 26; python3 hx.py 27 33 del     # larger sizes, up to transposition
python3 hp.py 1 480               # random shapes with 6 to 9 rows (seed, seconds)
python3 qpairs.py 15; python3 skew.py 50
python3 cert.py 6 2 12 c6.json "(1,2,4)" 60; python3 cert.py 7 3 150 c7.json "(1,2,3,5)" 14    # search for certificates
python3 vwin.py c6.json; python3 vwin.py c7.json  # certificates tested on finite shapes
python3 gen_near_lean.py          # writes lean/five_rows/NearRectangle5.lean
```

## Other computations

`cd scripts && ./run_all.sh` rebuilds everything in `logs/`. Each log starts with its command and ends with exit code and time.
Needs g++, python3, python-flint, sympy, numpy, scipy.

The 122 generated files `Cert/N*.lean` are in the separate archive `three-threads-certificates-v1.zip`; unpack it inside `lean-cert/`, or rebuild them with `make_cert.py`.

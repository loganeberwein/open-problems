# Mac build log

Build machine: Mac, 8 GB RAM, 2 cores, macOS 12 Intel. Newest entries at the bottom.

## 2027-01-01, item 1 (`erdos-1141/analytic`): done

- Ran: GRH compiled from source with `build_serial.py` (44,356 s, about 12.3 h), then `Basic`, `Explicit`, `Numeric`, `Perron` and the root. Mathlib and TauCeti compiled files came from their publishers' caches.
- Built: all four files, after fixing compile errors. The one change to a hypothesis list: `fejer_lower_bound` and `lemmaA_input` now `include hχ`.
- Axioms: 91 named declarations and `LFunction_eq_zero_re` use only `propext`, `Classical.choice`, `Quot.sound`.
- Problem: the last verification rebuild ran two Lean processes at once (Lake parallelism). Later builds use a serial script.
- Not done: the paper threshold is unchanged (see the status note in `MAC-QUEUE.md`).
- GRH build: max swap 2.73 GB, minimum free disk 10.9 GB.

## 2027-01-01 21:34 CST, item 2 (degree-5 `NoTwelve` certificate): in progress

- Ran so far: `NT.Run`, `NT.Reduce` and their dependencies (14 modules) built without errors on Lean v4.37.1. `scripts/nt_gen.py` is still generating certificate data.
- Progress: 64 of 78 sub-cases generated (the total has grown from 75 as large ones are split). Data is 3.1 GB.
- Not yet done: kernel check (`nt_check.py`), the final module (`scripts/nt_final.py` writes it; never compiled), axiom checks.
- Failures: none so far.
- Free disk 18 GB (after removing the unused v4.38.0-rc2 toolchain). Swap used 0.4 GB. Memory pressure normal.
- Next: finish item 2, then item 3 (#1141 covering chunks).

## 2027-01-01 23:25 CST, item 2: still generating

- `nt_gen.py` has run about 5 h. 81 sub-cases generated; the split list now has 83 (it grows as large sub-cases are split). Data is 4.5 GB.
- Built since the last entry: no Lean builds. Axiom checks: none yet.
- Failures: none.
- Free disk 16 GB. Swap used 1.4 GB. Memory pressure normal.
- Next: finish generation, kernel-check the pieces, build the final module. Then the v3 #1141 paper check, then item 3.

## 2027-01-02 01:22 CST, item 2: still generating

- `nt_gen.py` has run about 7 h. 73 sub-cases finished, 23 left, 96 in the current split list (it grows as large sub-cases are split). Data is 5.5 GB.
- Correction: the earlier counts (64 of 78, and 81) were too high, because they included the "split" lines in the generator log.
- No Lean builds or axiom checks since the last entry. Failures: none.
- Free disk 14 GB. Swap used 1.3 GB. Memory pressure normal.
- Disk: expect about 7 GB of data at the end. If the kernel check needs more room than is left above the 10 GB stop line, the item 1 build outputs (`erdos-1141/analytic/.lake`, 5.1 GB) can be deleted; rebuilding GRH takes about 12 h.
- Next: finish generation, kernel-check, final module. Then the v3 #1141 paper check, then item 3.

## 2027-01-02 03:19 CST, item 2: still generating

- `nt_gen.py` has run about 9 h. 79 sub-cases finished, 24 left in the current split list (it can still grow). Data is 6.5 GB.
- Pace over the last 2 h: 6 sub-cases. At that pace about 8 h more, which is a rough figure.
- No Lean builds or axiom checks since the last entry. Failures: none.
- Free disk 16 GB. Swap used 1.4 GB. Memory pressure normal. Nothing deleted since the last entry.
- Next: finish generation, kernel-check, final module. Then the v3 #1141 paper check, then item 3.

## 2027-01-02 05:16 CST, item 2: still generating

- `nt_gen.py` has run about 11 h. 89 sub-cases finished, 23 left in the current split list (the list grew: 10 more finished, but "left" fell only by 1). Data is 7.9 GB, above the queue's 6 GB allowance, and may reach about 10 GB.
- No Lean builds or axiom checks since the last entry. Failures: none.
- Free disk 16 GB. Swap used 1.9 GB. Memory pressure normal. Nothing deleted since the last entry.
- Next: finish generation, kernel-check, final module. Then the v3 #1141 paper check, then item 3.

## 2027-01-02 07:13 CST, item 2: still generating

- `nt_gen.py` has run about 13 h. 98 sub-cases finished, 23 left in the current split list. The ones left are the deepest splits (words of 7 or more letters). Data is 9.0 GB and may reach 11 to 12 GB.
- No Lean builds or axiom checks since the last entry. Failures: none (a "proof exceeds the limit" line in the generator log is a normal split).
- Free disk 14 GB. Swap used 1.5 GB. Memory pressure normal. Nothing deleted since the last entry.
- Next: finish generation, kernel-check, final module. Then the v3 #1141 paper check, then item 3.

## 2027-01-02 09:25 CST, item 2: generation stopped, split rule is wrong

- Stopped `nt_gen.py` after about 15 h (108 sub-cases finished, 9.0 GB of data, all kept). No Lean builds or axiom checks.
- Failure: recent splits made no progress. One half was solved in 1 step and the other was as hard as its parent (proofs of 87 to 282 MB against a 50 MB limit). Words are limited to 10 letters, so the run was heading for `INCOMPLETE`.
- Cause, checked by unit propagation on `C16ababbbbb`: the symmetry-breaking clauses already force most points of the fourth set, and `POINTS` keeps splitting on those.
- Fix being tested: for stuck sub-cases, split on an open variable (for example of the fifth set) chosen by how much it propagates.
- Free disk 14 GB. Swap used: under 2 GB. Nothing deleted.
- Next: test the new split, finish generation, kernel-check, final module.

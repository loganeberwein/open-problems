# k = 8 step test: notes (θ₃,₈ parked as future work)

Source: k8-step-package-v2 (all runs on 2026-12-29, 2 cores, OR-Tools 9.15). Labels: **[Proved]** has a written proof in the θ₃,₇ paper (papers/degree-three-seven-nine); **[Computed]** is an exact computation, not a proof; **[Open]** is unsettled. Nothing here is Lean-verified.

## Setting

A minimal counterexample H to a lower bound D(H) ≥ L(m) is split at a degree-3 vertex (paper Lemma 4.1), giving r + 2 components and r + 3 constraints. The step test enumerates every split and trace matrix that the filters allow. What survives is what a proof must still exclude.

Filters and their status:
- HALL, PAIR, LEAF, ROWCAP, EXCH: **[Proved]** (Lemmas 2.2, 4.3, 4.5; rule (T); a vertex x of C lies in at most 3 − d_C(x) constraints).
- THREE: exact enumeration for 3-edge components.
- REAL: CP-SAT realizability of a component's traces. Its removals **do not count** until each has a proof log or a written argument. The OR-Tools 9.15 LRAT check (`check_lrat_proof`) crashes on these models, so no proof logs exist. Every REAL removal is logged in `runs/real_removed_queries.jsonl` of the v2 package: 3,128 five-edge and 10 seven-edge queries at k = 8, and 106 five-edge queries at k = 7.
- TRIPLE (three-class exchange gadget): **not proved**, off in every run below.

## The CP-SAT enumerator (`--cp`)

CP-SAT enumerates only the trace matrices that already satisfy column sums, ROWCAP, HALL, PAIR and LEAF. Every auxiliary variable is exactly determined, so no solution repeats. Each solution then goes through the same full check (`check_matrix`) as the Python enumerator, so the CP layer only prunes.

**[Computed]** Its output is identical to the Python enumerator on k = 6 (r ≤ 1), k = 7 (r = 0) and k = 8 (r = 0, 2223 survivors with REAL off). It turns the k = 6, r = 2 case from more than 20 minutes (unfinished) into 4 s.

Other v2 changes:
- Each work item is split by its first constraint's traces, so both cores share large items.
- REAL uses a pairwise encoding of "no minimum transversal meets both traces". It is equivalent to the per-cover form (no disagreements on 60 random queries).
- `--items-from` re-runs only the splits listed in a survivor file (two-pass REAL).

## Controls (θ₃,₇ paper)

**[Computed]** k = 6, table `{5:12,7:12,9:12,('r',0):12,('r',1):12,('r',2):12}`: every survivor (5, all at r = 0) has a single-edge component; r = 1 and r = 2 leave none. `analyze_survivors.py` gives STEP CLOSES.

**[Computed]** k = 7, table `{5:13,7:14,9:15,('r',0):15,('r',1):14,('r',2):16}`, TRIPLE off:

| filters | r = 0 survivors (without a single-edge component) | r = 1 survivors |
|---|---|---|
| all, including REAL | 28 (3) | 0 |
| proven only (REAL off) | 45 (9) | 18 |

With proven filters only, the survivors are exactly what the paper treats by hand:
- r = 0: the 9 survivors without a single-edge component all have a 3-edge component with D = 12 and traces (2,2,0). These are the type II cases (Lemma 5.5).
- r = 1: all 18 are the exceptional configuration of Section 6 (m(H) = 17, D(H) = 13, a small component J with traces 2, 2, two 5-edge components with D = 13).

This confirms the paper's computational claim without the unproven gadget.

## k = 8, strong table `{5:14,7:13,9:15,('r',0):15,('r',1):16,('r',2):14}`

The table is conjectured. The entries at m ≤ 9 are exact minima **[Computed]**; the entries for m ≥ 11 are the largest the chain examples allow **[Open]**. The step bound on r is r ≤ 3.

**[Computed]** Survivors with REAL on components of at most 5 edges:
- r = 0: 914 survivors, 845 without a single-edge component.
- r = 1: 43,254 survivors, 42,881 without.
- r = 2 and r = 3: not finished.

The smallest concrete shapes are m(H) = 13 (r = 0; components of 7 and 3 edges) and m(H) = 15 ((7,5) and (9,3)). The (·,3) cases with traces (2,2,0) at a small component have the type II shape.

- **REAL on 7-edge components (pass 2, r = 0 only):** stopped after about 30 minutes with 10 removals. A single query can exceed 120 s.
- **Is the table true at 13 edges?** The exact search for a counterexample to the table at m = 13 (split r = 0, (7,3), D ≤ 15) ended UNKNOWN after 1200 s. At m = 15 the model cannot be built: one clause per set partition of 15 points into at most 7 blocks of size at most 3.

**Conclusion [Likely]:** with these filters the k = 8 step is far from closing. It needs a new reducible configuration, not more compute, and the strong table is unverified from m = 13 on.

## Note: a θ-only target needs a different argument for large r

**[Proved]** θ₃,₈ ≤ 3/16 needs only D(H) ≥ k = 8 for every connected critical H with Δ ≤ 3 and m = 2τ − 1. Take Λ = k in the reduction of paper Section 3. Then Φ = 3n − 2kτ is additive over components, unchanged by edge deletion, and nonnegative on a single edge. That gives 2kτ ≤ 3n, i.e. τ ≤ 3n/16. The lower bound 3/16 is Theorem 4.5 of the k = 5 paper.

But this step test bounds r only through the budget (r + 2)·L_min ≤ D(H) + 3k − 3 + kr. That bound is finite only when every table entry exceeds k.
- With entries of 8–10 (the θ-only table `{5:14,7:13,9:15,('r',0):9,('r',1):10,('r',2):8}`) there is no bound on r, and the run's automatic r limit never terminated.
- With entries of at least 9, r ≤ D_max + 3 ≈ 17, far beyond what the enumeration can handle.

So a proof of θ₃,₈ through D ≥ k must control large r by another argument, for example a structural bound on how many components a split can have, not by this budget.

## Needed for θ₃,₈ (future work) **[Open]**

1. A step that closes at every r, for some table with all entries ≥ 8, plus the large-r argument above if the entries come close to k.
2. A k = 8 version of the type I/II lemmas and the final count. The count needs D(H) < 2k = 16, and km ≤ 2D + 3n₃ must fail.
3. A certificate for every REAL removal: for example, a CNF encoding checked by DRAT (kissat plus drat-trim), or Lean `decide` for 5-edge components.
4. Lean formalization of the k = 8 analogues of paper Sections 3–7.

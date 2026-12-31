# Conjectured D-tables for k = 8, 10, 11, 12, and what the step must exclude

**Setting.** H is connected, critical, k-uniform, Δ ≤ 3, with m = 2τ − 1 edges (m odd); D = 3n − km. A table L assigns a lower bound L(m) to every odd m. *Theorem D(k, L)* claims D(H) ≥ L(m) for all such H. If L(m) ≥ 3k/2 for every m, Theorem D(k, L) implies Henning–Yeo Conjecture 12 at k: by the reduction of paper Section 3, Conjecture 12 is equivalent to 2D ≥ 3k for these H.

Rules every table obeys:
- **Congruence:** D ≡ −km (mod 3), so every entry has that residue.
- **Fixed entries:** L(1) = 2k and L(3) = Λ_k = 3⌈3k/2⌉ − 3k. Both are exact, proved in paper Section 3.
- **Small m:** the entries at m = 5, 7, 9 are the exact minima. [Certain, computed: m ≤ 7 by full search, m = 9 by search over the split shape forced by Lemma 4.1.]
- **Upper limit:** a valid table can be no larger than the chain examples allow at any m (a chain is an explicit hypergraph). So the chain values below cap the entries for m ≥ 11.
- **STRONG** is the largest table those caps allow. **FLOOR** is the weakest table that still implies Conjecture 12. Any table between them is also worth testing.

The keys `('r', j)` cover every odd m ≥ 11 with m ≡ j (mod 3).

## k = 8 (congruence D ≡ m mod 3; Λ = 12; need 2D ≥ 24)

| m | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| exact min D | 16 | 12 | 14 | 13 | 15 | ? | ? | ? | ? | ? | ? |
| chain (upper bound) | – | 12 | 14 | 13 | 15 | 14 | 16 | 15 | 17 | 16 | 18 |

- STRONG₈ = `{5:14, 7:13, 9:15, ('r',0):15, ('r',1):16, ('r',2):14}`. Step bound: r ≤ 3.
- FLOOR₈ = `{5:14, 7:13, 9:15, ('r',0):12, ('r',1):13, ('r',2):14}`. Step bound: r ≤ 2.

**What the step must exclude (STRONG₈, r = 0, complete run with REAL limited to components with at most 5 edges):** 914 survivors, 845 with no single-edge component. Grouped by concrete shape, as (m(H); component edge counts):

| m(H) | comps | patterns | example (D_H; [D, m] per component; traces) |
|---|---|---|---|
| 13 | (7,3) | 10 | 13; [12,3],[22,7]; [[0,2,2],[7,5,5]] |
| 15 | (7,5) | 6 | 12; [14,5],[19,7]; [[0,3,3],[7,4,4]] |
| 15 | (9,3) | 6 | 12; [12,3],[21,9]; [[0,2,2],[7,5,5]] |
| 19 | (9,7) | 261 | 13; [13,7],[21,9]; [[2,2,7],[5,5,0]] |
| 19 | (11,5) | 6 | 13; [14,5],[20,m≡2]; [[0,3,3],[7,4,4]] |
| 19 | (13,3) | 6 | 13; [12,3],[22,m≡1]; [[0,2,2],[7,5,5]] |
| 21 | (9,9) | 39 | 12; [15,9],[18,9]; [[3,3,5],[4,4,2]] |
| 21 | (13,5), (15,3) | 3, 6 | as above |
| 25 | (13,9), (15,7) | 76, 261 | |
| 27, 31, 33 | (15,9), (15,13), (15,15) | 50, 76, 39 | |

(Full list: `reference/survivors_k8_strong_r0.jsonl`. The r = 1, 2, 3 cases are not yet run.)

Reading this list:
- **Type II shape.** In the rows with a 3-edge component D = 12 (every vertex has degree 2, |E_i ∩ E_j| = 4), the traces at it are two separated 2-sets inside one E_i ∩ E_j. This is the k = 7 type II shape. The k = 7 template (Lemma 5.5 and the count in Section 7) closes it: degree-3 vertices number at most |g₁ \ V(J)| + |E₁ ∩ E₂| = 6 + 4 = 10, so 8m ≤ 2·13 + 30 gives m ≤ 7, below 13. [Likely; the k = 8 form of the lemma that all degree-3 vertices share one edge F still has to be written.]
- **Rows with a 5-edge component** survive the 5-edge REAL test, so they need either the exchange in a stronger form or a 7-edge REAL test on the partner component.
- **Rows with 7- and 9-edge components** (the bulk) are untested by REAL at the default limit. Running with `--real-max-m 7` is the first thing that can remove them. Nothing tests 9-edge components yet.
- **Decisive single check:** does a 13-edge hypergraph with split (r = 0; 7, 3) and D ≤ 15 exist? If yes, the STRONG₈ entry 16 at m ≡ 1 is false. On 2 cores this returned UNKNOWN after 560 s (`check_survivors.py` runs it first).

## k = 10 (congruence D ≡ 2m mod 3; Λ = 15; need 2D ≥ 30)

| m | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| exact min D | 20 | 15 | 19 | 17 | 18 | ? | ? | ? | ? | ? | ? |
| chain (upper bound) | – | 15 | 19 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |

- STRONG₁₀ = `{5:19, 7:17, 9:18, ('r',0):21, ('r',1):20, ('r',2):19}`. Step bound: r ≤ 3.
- FLOOR₁₀ = `{5:19, 7:17, 9:18, ('r',0):15, ('r',1):17, ('r',2):16}`. Step bound: r ≤ 3.

The chain values grow with m, so STRONG₁₀ is the minimum over each residue class. The true minimum for large m is likely set by other structures.

**What the step must exclude (STRONG₁₀, r = 0, PARTIAL run, 280 s on 2 cores):** at least 1135 survivors, 1063 with no single-edge component. Smallest shapes, as (m(H); comps):

| m(H) | comps | patterns | example (D_H; [D, m] per component; traces) |
|---|---|---|---|
| 15 | (7,5) | 142 | 18; [19,5],[26,7]; [[2,3,3],[7,6,6]] |
| 15 | (9,3) | 35 | 18; [15,3],[30,9]; [[1,2,2],[8,7,7]] |
| 21 | (9,9) | 200 | |
| 21 | (11,7) | 336 | |

## k = 11 (congruence D ≡ m mod 3; Λ = 18; need D ≥ 17)

| m | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| exact min D | 22 | 18 | 20 | 19 | 21 | ? | ? | ? | ? | ? | ? |
| chain (upper bound) | – | 18 | 20 | 19 | 21 | 20 | 22 | 21 | 23 | 22 | 24 |

- STRONG₁₁ = `{5:20, 7:19, 9:21, ('r',0):21, ('r',1):22, ('r',2):20}`. Step bound: r ≤ 2.
- FLOOR₁₁ = `{5:20, 7:19, 9:21, ('r',0):18, ('r',1):19, ('r',2):17}`. Step bound: r ≤ 2.

**What the step must exclude (STRONG₁₁, r = 0, PARTIAL run):** at least 183 survivors, 172 with no single-edge component. The smallest have m(H) = 15: (7,5), with D_H = 18, [20,5],[28,7], traces [[0,4,4],[10,6,6]]; and (9,3), with [18,3],[30,9], traces [[0,3,3],[10,7,7]]. The (9,3) case is the type II shape for k = 11 (traces of size 3 inside one E_i ∩ E_j of a small component).

## k = 12 (congruence D ≡ 0 mod 3; Λ = 18; need D ≥ 18)

| m | 1 | 3 | 5 | 7 | 9 | ≥ 11 |
|---|---|---|---|---|---|---|
| exact min D | 24 | 18 | 21 | 21 | 21 | ? |
| chain (upper bound) | – | 18 | 21 | 21 | 21 | 21 (constant) |

- STRONG₁₂ = `{5:21, 7:21, 9:21, ('r',0):21, ('r',1):21, ('r',2):21}`. Step bound: r ≤ 2.
- FLOOR₁₂ = 18 for every m ≥ 11, with 21 at m = 5, 7, 9. Step bound: r ≤ 2.

**What the step must exclude:** the r = 0 run did not finish. Its first 280 s produced one survivor, which has a single-edge component.

## Turning a run into a proof or a counterexample

1. **`analyze_survivors.py` prints STEP CLOSES** (for every r ≤ the step bound). Then Theorem D(k, table) holds, and with it Conjecture 12 at k. The write-up is paper Sections 3–7 with this k's constants:
   - every filter used is a lemma (HALL = 2.2, PAIR = 4.3, ROWCAP and LEAF = Section 4 rule (T), THREE = 5.3 generalised, EXCH = 4.5);
   - the single-edge cases give type I vertices with the reported q;
   - the analyser checks the closing count km ≤ 2D + 3(k − q).

   Every survivor that REAL removed needs a certificate for Lean: a CP-SAT proof log, or a hand argument.
2. **STEP OPEN.** Run `check_survivors.py`. It takes each case without a single-edge component, in increasing m(H), and searches exactly for a connected hypergraph with that split, τ ≥ (m+1)/2 and D < table(m). By Lemma 2.3 such a hypergraph is automatically critical.
   - **FEASIBLE:** an explicit hypergraph, so the table entry at m is false. Lower it (keeping the residue) and rerun. If 2D < 3k, it is a counterexample to Henning–Yeo Conjecture 12 at k.
   - **INFEASIBLE:** that shape cannot go below the table at that m. This settles one m only, while a class ('r', j) contains infinitely many. The shape then needs a lemma valid for the whole class, for example the type II template above, or REAL on the component.
   - **UNKNOWN:** raise `--tl`.
3. **Single-edge cases with r ≥ 1** are not covered by the type I argument, because an R-edge may meet F without containing v. The analyser lists them separately.

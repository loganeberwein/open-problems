# Partial results

Partial results, reductions, verified computations and documented dead ends from an AI-assisted research program on open problems, mostly Erdős problems (erdosproblems.com). Lean-verified results live in the folders at the top level of this repository. Nothing here claims to solve the problem it is filed under, with one exception: `erdos-sos-alternative-proof` is a Lean-checked second proof of a problem that others solved first.

Every item in every folder carries exactly one label:
- **[Proved]**: full argument given, plus how it was checked (by hand, by a fresh adversarial AI referee, or by brute force on small cases).
- **[Conditional on GRH]**: a full argument that assumes the Generalized Riemann Hypothesis.
- **[Reduction]**: an exact equivalence or implication, with proof.
- **[Computed]**: exact range and method, and whether the search was exhaustive or sampled.
- **[Heuristic]** or **[Conjecture]**: evidence only.
- **[Unreproduced]**: the work was done in a past session but the code or logs are missing, so it cannot be re-run from this repository.

Each folder also lists the routes that were tried and why they failed. They are recorded so nobody has to repeat them.

| Folder | Problem | Strongest item |
|---|---|---|
| [1141](1141/) | Erdős #1141 (largest good number) | [Reduction] GRH for real characters χ_D, D > 0 (a case of GRH for Dirichlet L-functions, which has a public, unrefereed Lean proof) ⇒ 1722 is the largest good number; rewritten paper, exact arithmetic with computer verification; not yet fully Lean-verified |
| 25 | Erdős #25 (log density after removing one residue class per modulus) | [Proved by hand, no referee; may be folklore] Lemma 2 (residue-0 case at every finite x); counterexample family to two natural targets |
| 64 | Erdős #64 (cycle of length 2^k at min degree 3) | [Reduction] conjecture ⇔ f(k) ≥ 2^(k+1) |
| 124 | Erdős #124 (BEGL conjecture) | [Computed] bases {3,4,5} satisfy k = 1, 2, 3 |
| 203 | Erdős #203 | [Unreproduced] no covering with period ≤ 120,000 (sweep script lost; single periods 5040 and 720720 reproduced by `verify203.py`) |
| 261 | Erdős #261 (sums of a/2^a) | [Reduction] continuum question for x = 1 ⇔ infinitely many zeros of e_{n+1} = \|2e_n − n\|; 17 zeros to 2.3×10^11; zeros forced into 6 residues mod 64 |
| 273 | Erdős #273 (coverings by moduli p−1) | [Reduction] parity reduction and 2-adic path reframing |
| 288 | Erdős #288 (harmonic sums of two intervals) | [Proved] no prime in (N/2, N]; [Computed] all endpoints ≤ 7000 |
| 317 | Erdős #317 part 2 | [Computed] every n in [5, 10^10] has a top prime p with lcm(1..n)/p ≢ ±1 (mod p), so no signed sum equals ±1/lcm; [Reduction] top-prime form |
| 364 | Erdős #364 (three consecutive powerful numbers) | [Computed] no triple with middle < 10^5000 whose outer terms' cube parts multiply to ≤ 10^6 (all Pell families B ≤ 10^6) |
| 366 | Erdős #366 (2-full n, 3-full n+1) | [Computed] none with n < 10^24; none of any size on 655 of 671 shape curves (b ≤ 100, K ≤ 3888) |
| 396 | Erdős #396 (n(n−1)⋯(n−k) divides C(2n,n)) | [Proved] block must be √(2n)-smooth; [Computed] exact counts to 10^8 (slowly rising densities); kernel: lower bound for k+1 consecutive smooth integers + digit equidistribution |
| 461 | Erdős #461 (distinct smooth parts of t consecutive integers) | [Proved] D ≥ c√t, anchor-deficiency and small-prime anchoring theorems; [Reduction] to Conjecture Z (primes ≤ √t only); [Computed] Z exact for t ≤ 100 |
| 458 | Erdős #458 | [Computed] no counterexample below 2^64; [Proved] conditional theorem |
| 488 | Erdős #488 | [Proved] max A ≤ n < 4·min A |
| 634 | Erdős #634 (triangles cut into N congruent triangles) | [Computed] structure of the open cases |
| 647 | Erdős #647 | [Proved] any solution n > 72 sits on a 4-prime Cunningham-type chain; [Computed] no solution in (24, 10^12] |
| 680 | Erdős #680(i) (lpf(n+k) > k²+1) | [Computed] exceptions ≤ 2·10^8 are exactly {1,3,7,13,23,31,113,115}; [Proved] holds with k^1.904 unconditionally and k²/(4 log²(k+2)) via RH |
| 684 | Erdős #684 | [Proved] exceptional-set bound |
| 699 | Erdős #699 | [Proved] j = n/2 case except i a prime ≥ 7 |
| 711 | Erdős #711(i) | [Reduction] CRT/Hall form; [Computed] the natural length-5 path encoding grows like N^3 |
| 835 | Erdős #835 | [Proved] symmetry-matching lemma; 176 symmetry types at k = 16 |
| 850 | Erdős #850 (Erdős–Woods, three shifts) | [Proved] no solution when x(x+2), y(y+2) share a squarefree part, or when a shift is a prime power; [Reduction] equivalent to the level-{1,2,4} case of the Erdős support problem; [Computed] none with y ≤ 10^9 |
| 891 | Erdős #891 (intervals of length p₁⋯p_k contain an n with ω(n) > k) | [Proved] anchor reduction: every failing window sits around a p_k-smooth multiple of p₁⋯p_k; [Computed] k = 2 holds for 4373 ≤ n ≤ 10^100 |
| 985 | Erdős #985 | follows from the literature plus Alpöge's GRH (announced Nov 2026, Lean-certified, not yet refereed); not our theorem |
| 1094 | Erdős #1094 (least prime factor of C(n,k)) | [Proved] anchor lemma (n ≥ k² exceptions sit at divisors of k!); [Computed] exception list complete for k ≤ 46 |
| abc-cluster | Erdős #850, #364, #366, #367/#935, #936 | Catalog of abc reductions with novelty status and the finite check each needs if the announced abc is effective |
| althofer-9n1 | Althöfer 9n+1 prize | [Computed] no positive cycle with minimum < 4·10^6 and length ≤ 300 |
| althofer-stochastic-collatz | Althöfer stochastic Collatz prize | [Reduction] prize ⇐ block-drift lemma; [Computed] the lemma holds with margin on every start tested |
| [erdos-sos-alternative-proof](erdos-sos-alternative-proof/) | Erdős–Sós conjecture (first proved by GPT-6 Astra, Sept 2026, with an existing Lean verification by T. Adamczewski; short proof by Riordan–Scott) | [Proved] second proof, checked in Lean, through a weighted vertex inequality (Claim W: possibly new, not a priority claim); found after those proofs were public, so not independent of them |
| green-harper | Green–Harper conjecture (composite in A + B) | Barrier map: count-only sieves stop at √N (squares fake); toy lemma on squares (known special case) |
| prize-triage-2026-12 | 56 Left to Solve problems | Provisional triage of all 56 (one short subagent run each, some sources blocked); [Computed] #128 (no counterexample among weighted blow-ups of triangle-free graphs ≤ 12 vertices), #101/#588 search |
| roots-erdos-turan-squarefree | Roots of #28/#40/#66 and #208/#145 | [Reduction] finite form of Erdős–Turán; [Computed] K-bounded bases exist up to N = 5 (K = 1), 55 (K = 2) |
| shub-smale | P_C vs NP_C via multiples of k! (Shub–Smale) | [Proved] one addition costs ≥ c·k^0.6687 (via Fouvry); [Computed] two-addition lattices balanced up to k = 2000 |
| book-ramsey-3-11 | Book Ramsey number R(B3, B11) = 28 | [Computed] independent SAT confirmation of a value already on Leaps in Bounds (PR 392, merged 2026-12-10); Lean check uses `native_decide` |
| stembridge-three-row | Stembridge immanant positivity, three-row experiments | [Computed] drift identity holds and drifts are nonnegative on random words; conjecture open. Injection for λ = (kb, b, …, b) (positivity already known; written proof in [three-threads](three-threads/)) |
| [three-threads](three-threads/) | Stembridge immanants; descent polynomials of permutations with long cycles; natural descents of tableaux; balanced arrays for matroids | [Proved] N_λ real-rooted for every shape with at most four rows or columns, and (computer-assisted) for the listed five-row cells; removing a corner interlaces for hooks and two rows or columns; balanced arrays real-rooted and interlacing for sums of parallel extensions of uniform matroids; D(n,k), D(n+1,k') interlace strictly (n ≥ 128 proved, 6–127 computed). In Lean with Mathlib (4.37.1): the box lemma and real-rootedness for at most three rows (for the determinant formula). Algebraic identities behind the other theorems are Lean-kernel-checked (core Lean, 4.36.0 and 4.37.1), as are the 6–127 sign tests (4.36.0); those theorems are not formalized |

AI use: The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

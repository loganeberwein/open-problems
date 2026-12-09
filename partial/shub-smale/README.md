# P_C vs NP_C via factorial multiples (Shub–Smale): the additions dial

## Problem

**Elementary statement.** Start from the numbers 1 and 2. At each step, add, subtract or multiply two numbers you already have. Let μ(k) be the fewest steps needed to reach *some* nonzero multiple of k! = 1·2·…·k. Shub and Smale (Duke 1995) showed that if μ(k) is not bounded by any fixed power of log k, then P ≠ NP in the Blum–Shub–Smale model over the complex numbers (P_C ≠ NP_C). Both statements are open.

**Prize.** None. Clay's prize covers only classical P vs NP. The τ-conjecture, a stronger sufficient condition, is Smale's 4th problem; it carries no prize.

## Status (1 Dec 2026)

- **Lower bound.** Trivial only: μ(k) ≥ log2 log2 k! ≈ log2 k. No explicit integer sequence is known to need more than this kind of size bound.
- **Upper bounds.**
  - Unconditional: μ(k) ≤ exp(O((log k)^{2/3}(log log k)^{1/3})) (L. Zhang, arXiv:2610.28338, genus-2 Jacobians).
  - Under a fixed zero-free strip for ζ: μ(k) ≤ exp(O(√(log k · log log k))) (L. Zhang, arXiv:2610.36588). RH (Alpöge 2026) supplies that strip, so this bound becomes unconditional if RH is accepted.
- **Weakest open version.** Any lower bound of the form μ(k) ≥ (log k)^{1+ε}.

Labels follow the repository convention: [Proved], [Reduction], [Computed], [Heuristic], [Conjecture].

## Results here

Programs follow the de Melo–Svaiter convention: start from {1, 2}, gates +, −, ×. Let s be the number of +/− gates, and μ_s(k) the cheapest multiple of k! using at most s of them. Let L_k = lcm{ord_p(2) : p odd prime ≤ k}.

**Dial D [Reduction, corrected after referee].** The Shub–Smale hypothesis is equivalent to: for every c and every s(k) ≤ (log k)^c, μ_{s(k)}(k) > (log k)^c for infinitely many k. This holds because a program of length τ has at most τ additive gates. (An earlier "for all k, ω(1)" version was strictly stronger and is withdrawn.) The dial needs s growing polylogarithmically. Settling a constant rung such as s = 1 does not approach the limit; it only marks where counting methods stop.

**Lemma A [Proved; referee: holds].** Under the start-{1,2} convention: μ_1(k) ≥ log2 L_k − 1, and μ_1(k) ≤ 2·log2 L_k + O(log k).
- Before the single additive gate, every value is a power of 2. The gate yields 0, ±(a power of 2), or ±2^e·(2^d ± 1) with d ≤ 2^τ.
- Every odd prime up to k must divide 2^d ± 1. That forces L_k | 2d, and building 2^d costs at least log2 d steps.
- Under Shub–Smale's start-{1} convention, 2 = 1 + 1 uses up the only gate. This rung is then s = 2.

**Lemma B [Proved, citing Fouvry 1985; fixed after referee].** log L_k ≥ c·k^{0.6687} unconditionally.
- Fouvry: at least c·x/log x primes p ≤ x have a prime factor q > p^{0.6687} of p − 1.
- Restrict to p > k/A with A > 2/c. Then at least (c/2)·k/log k of those primes remain. (Restricting to p > k/2, as in the first draft, fails when c < 1/2.)
- For all but O(k^{0.663}) of those primes, q divides ord_p(2). Otherwise ord_p(2) < k^{1−θ}, and at most n primes have order n.
- Each such q is shared by at most k/q primes, so the distinct q's multiply to e^{c·k^{0.6687}}.
- Baker–Harman's exponent 0.677 would improve the constant θ.

**Corollary [Proved].** μ_1(k) ≥ c·k^{0.6687}. With one addition, building a multiple of k! costs exponentially many steps in log k. **Rung s = 1 of the dial is settled.** No prior statement was found; it is treated as folklore until shown otherwise.

**Lemma C [Proved].** For two additions with a fixed first base w, the exponent pairs (a, b) for which 2^a·w^b ≡ ±1 mod every odd prime p ≤ k (p ∤ w) form a lattice Λ_w of index ≥ L'_k/2. Two independent relations of size ≤ T force 2T² ≥ index, so the second-shortest relation has size ≥ ½·√L'_k. At most one direction can be cheap.
- Λ_w lets the sign vary with p. Real programs use one fixed sign, so their solutions form a subset of Λ_w, and the bound still applies.
- Lemma C does not show that the cheap direction is expensive. That is the kernel.

**Fake world F [Computed + Proved].** In F_2[t], one addition is enough to make the analogue cheap. The polynomial t^n + 1 with n = lcm(2^j − 1 : j ≤ d) is divisible by every irreducible polynomial of degree ≤ d except t. The factorial analogue (k ≈ 2^d) therefore costs O(d²) = O((log k)²) gates. Checked for d ≤ 12 (`ff_s1.py`).
- Lemma A's analogue still holds in F_2[t], but Lemma B's fails: there, log L ≤ d²/2. So Lemma B is false in characteristic p, and any proof of it must use a characteristic-0 fact. The referee also checked multiplicities independently for d ≤ 6.
- Our proof uses Fouvry: the "clocks" p − 1 take about k/log k different values with large prime factors. In F_2[t] the clocks 2^j − 1 take only d values.

**Two additions [Computed].** For each k, the shortest lattice vector is exact (Gauss reduction), not sampled.
- Coverage: k ∈ {100, 200, 400, 700, 1000, 1500, 2000}; fixed bases w ∈ {3, 5, 7, 9, 17, 31, 33, 257}; separately, every w = 2^m ± 1 with m ≤ 60. All ±1 and mixed-sign forms are included.
- In every case the shortest and second-shortest relations both have size ≈ √index. The lattice is **balanced**, not skewed.
- Best two-addition cost ≈ 0.22k at k = 2000 (log2 ≈ 436), versus the one-addition cost log2 L_k ≈ 609. A second addition buys a constant factor of about 0.7 (`s2_fixed_base.py`, and the earlier m ≤ 400 search in `few_additions.py`).

**Other computations [Computed].**
- Exhaustive search over all programs of length ≤ 6 (start {1, x}): the maximum number of distinct integer roots in [−70, 70] is 1, 2, 3, 3, 4, 5; the length-6 winner is x(x² − 1)(x² − 4). (Script not preserved.)
- log2 L_k at k = 300, 1000, 3000, 10000: 113, 339, 885, 2689 (`verify_fa.py`).

## Kernel card (rung s = 2)

1. **Kernel, in plain terms.** Let w = 2^m ± 1. Show that the pairs (a, b) with 2^a·w^b ≡ ±1 modulo every odd prime p ≤ k cannot all lie close to a single line. Precisely: the shortest nonzero pair has size ≥ index^δ for some fixed δ > 0. Combined with Lemmas B and C, this gives μ_2(k) ≥ c·k^{0.6687·δ} [Reduction]. The data say δ ≈ 1/2.
   Heuristic: Λ_w has index ≈ e^{k^θ}, and there are only about X³ triples (m, a, b) of size ≤ X, so a solution should need X ≳ e^{k^θ/3}. No prior statement of the kernel was found; it is assumed folklore until shown otherwise.
2. **Missing primitive.** A uniform bound on how skewed the relation lattice of a two-generator multiplicative group can be modulo all primes up to k. Equivalently: no small S-unit 2^a·w^b is ≡ ±1 modulo the primorial. Size alone gives only max(m, |a|, |b|) ≳ √k. The answer must fail in F_2[t], where the analogue is cheap already at s = 1.
3. **Required ingredients.** Multiplicative structure through the group orders ord_p(2) and ord_p(w); additive structure through the single relation w = 2^m ± 1. They interact in how the discrete logarithm of w relative to 2 is distributed across primes.
4. **Supplier candidates.**

   | Candidate | What it gives | Limit |
   |---|---|---|
   | Kummer theory + Chebotarev in Q(ζ_q, 2^{1/q}, w^{1/q}) | Distribution of discrete-log ratios over primes | Effective uniformity needs GRH for Dedekind zetas (not unlocked by RH) |
   | Pseudopower bounds (Bach–Lukes–Shallit–Williams; Konyagin–Pomerance–Shparlinski) | Least integer that is a power of g mod all p ≤ x is ≥ exp(c√x/(log x)²) | Weaker, non-uniform-exponent analogue |
   | Subspace theorem / gcd bounds (Bugeaud–Corvaja–Zannier) | Control of S-unit differences | Constants depend on the number of primes |
   | p-adic linear forms in logarithms (Yu) | Bounds v_p(2^a w^b − 1) | One prime at a time |

5. **Dial.** s = 1: settled (c·k^{0.6687}). s = 2: open; computed value about 0.22k. s = polylog(k): the theorem. Ceiling: Zhang's circuits reach μ ≤ exp((log k)^{2/3+o(1)}), or exp(√(log k log log k)) under RH; any lower bound at large s must stay below this.

**Kernel classification.** The rung s = 2 is neither core nor sufficient for P_C ≠ NP_C. It is the first rung of the dial that the counting methods behind Lemma A cannot reach. For the parent problem, the sufficient kernel is the Shub–Smale hypothesis itself, which is a renaming and not a shrink.

## Routes tried

- **Size/height counting:** stops at log k. No explicit lower bound beyond size is known for any integer sequence.
- **Characteristic-blind arguments:** blocked by the F_2[t] fake (computed for d ≤ 12).
- **Lattice heuristic "cost ≈ log L / s":** false for large s; refuted by Zhang's circuits.
- **Two additions by size alone:** gives max(m, |a|, |b|) ≳ √k, i.e. cost ≥ ½·log2 k. Trivial.
- **Natural-proofs-type barrier for integer step counts:** none known; the nearest barrier (no efficient equations for VNP, conditional on permanent hardness) is about polynomials, and its transfer to single integers is open.

## Code

Python 3; `pip install sympy` for `few_additions.py` and `verify_fa.py`.

- `ff_s1.py 12`: fake world, one addition
- `few_additions.py k1 k2 ...`: one vs two additions, m ≤ 400
- `s2_fixed_base.py 100,200,... 60`: two-addition lattices and the Lemma C check (imports `few_additions.py`)
- `verify_fa.py`: divisibility checks and growth of L_k

## AI use

Claude (Anthropic) was used as a tool for literature search, computation and drafting. A separate Claude instance acted as adversarial referee and found two defects (Lemma B's restriction step and the dial's quantifiers), both fixed above. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

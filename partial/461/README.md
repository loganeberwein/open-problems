# Erdős Problem #461 — partial results

Research notebook compiled 2026-11-16. Confidence tags in this file: [Certain] = proved, or computed exactly; [Likely] = strong inference or cited result not re-derived; [Guessing] = heuristic. In the repository's labels, [Certain] items in sections 5–6 are [Proved] or [Reduction], and section 7 is [Computed].

## 1. Problem, status, notation

**Erdős Problem #461 is open.** Let s_t(m) be the t-smooth part of m: the product of all prime powers p^a exactly dividing m with p < t. Let f(n,t) be the number of distinct values of s_t(m) for m in [n+1, n+t]. The question: is there ε > 0 with f(n,t) > εt for all n and t? ([problem page](https://www.erdosproblems.com/461))

The only recorded result is Erdős–Graham's claim f(n,t) ≫ t/log t, with no proof given on the page or forum ([forum](https://www.erdosproblems.com/forum/thread/461)).

### Notation used throughout

- **Window**: positions y = 1..t (or 0..t−1), numbers n+y. Throughout, D = f(n,t).
- **s(y)**: the t-smooth part of n+y. **Rich**: s(y) ≥ t. **Poor**: s(y) < t. R = number of rich positions.
- **Capped smooth part s′(y)**: the product of p over prime powers p^j ≤ t dividing n+y. Since s′ is a function of s, the number of distinct s′ values is at most D.
- **Mass**: L(y) = log s′(y). **Overshoot**: O = Σ over rich y of (L(y) − log t).
- **Class of a prime power q**: positions y with q | n+y, an arithmetic progression of step q with about t/q points.
- **Large prime**: p > √t. **U1**: poor positions with exactly one large prime. **U2**: positions with two or more large primes, which are automatically rich.
- **Sub-window of p**: the class of a prime p, written as N+k for k < t/p. It is itself a window of t/p consecutive integers.
- **Anchor x***: a position such that n+x* is divisible by every p^⌊log_p t⌋ in a chosen set. **Anchored window**: all prime powers up to t pass through one x*. Offsets are written d = y − x*.
- **z-smooth part s_z(y)**: the part of s′(y) from primes ≤ z. **D_z**: the number of distinct values of s_z over the window. Ψ(x,z) counts the z-smooth integers up to x.
- **Height u**: n ≈ t^u.
- Evidence tags: [Certain] means proven or exactly computed; [Likely] means a strong inference; [Guessing] means filling a gap.

## 2. Executive summary

**No proof was found.** #461 now reduces cleanly to Conjecture Z, a statement about primes ≤ √t only. It holds exactly for every n at t ≤ 100 and within about 5% at t up to 6,000.

- **Height ≤ 2 is solved by known results.** For n ≤ t^(2+δ), Brun–Titchmarsh plus Friedlander–Lagarias (Theorem 2.4) gives D ≫ t. The open range is n ≥ t^(2+δ). [Likely; this follows from the cited theorems, but the argument wasn't written out to referee standard]
- **Proved [Certain]:**
  - D ≥ c√t by elementary means.
  - The anchor-deficiency bound D ≥ ((1−δ)t − 1)/2.
  - The small-prime anchoring theorem: if primes ≤ z are anchored, D ≥ #{z-smooth offsets}/2, whatever the large primes do.
  - D ≥ D_z for every z, and an exact reformulation of D_z.
  - The Ramaré reduction, the counting inequality D ≥ R + (t−R)/(exp((1.62t+O)/(t−R))+1), and the scale recursion.
- **The wall.** Every route that controls primes above √t ends in a union/stacking statement: one residue class per prime in (√t, t] cannot have a small union. That is a multi-scale relative of Ben Green's open Problem 43, which Green calls a Kakeya problem ([Green, 100 open problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)).
- **The backtrack.** The small-prime anchoring theorem shows that large primes don't matter once small primes are aligned. D ≥ D_z then removes large primes entirely.
- **Conjecture Z.** For z = √t, D_z ≥ c·Ψ(⌊t/2⌋, z). This would give D ≥ about 0.146t.
  - The exact minimum over all n equals Ψ(⌊t/2⌋, z) + 1 for t ≤ 100.
  - For t = 1,000 to 6,000 adversaries reach a ratio of 0.952–0.957 to that value, never lower.
- **Disproof attempts all failed.** Six adversaries were tried, plus reshuffle chains and direct D-minimization. The best is D/t ≈ 0.43 at t = 10,000 with a 30% rich share; restricting rich numbers below 10% forces D ≥ 0.50.
- **Most promising tool for Z.** Partial Hall's-theorem (distinct-multiples) arguments of the Erdős–Pomerance type ([arXiv 2607.10431](https://arxiv.org/pdf/2607.10431)), and GCD-graph compression in the style of Koukoulopoulos–Maynard.

## 3. Baseline and literature

The proven baseline for all n is f(n,t) ≫ t/log t (Erdős–Graham, claimed). Its proof could not be located in the problem page, the forum, or Erdős's 1981 survey; reconstructing it is open task #1.

| Source | What it gives for #461 | Status |
|---|---|---|
| Erdős–Graham (via [erdosproblems.com/461](https://www.erdosproblems.com/461)) | f(n,t) ≫ t/log t | Claimed; proof not found |
| [Forum thread #461](https://www.erdosproblems.com/forum/thread/461) | Matching {1..⌊t/2⌋} → values (edge i | s(m)). Hall fails at n = 1407302, t = 38: the set {13,15,16,17,18,19} has 5 neighbours | Kills the exact matching approach |
| Friedlander–Lagarias 1987, Thm 2.4 | ψ(x,y,z) > c·z for y = x^α, 1/2−η ≤ α ≤ 1−η, yz ≥ x^(1−η). With Brun–Titchmarsh this settles n ≤ t^(2+δ) | Known; covers bounded height only |
| Croot (quoting Friedlander–Lagarias) | Extension beyond height 2 only by β > 1−α−cα(1−α)³ | Tiny extension |
| Matomäki–Radziwiłł | x^ε-smooth numbers in almost all short intervals, with log losses | Typical windows only, not the worst case |
| [Ben Green, 100 Open Problems, #43](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) | One class a(p) mod p for each prime p in [N^0.51, 2N^0.51]: is the union ≫ N^(1−o(1))? Open, "Kakeya problem in dimension 2+ε". Easy for exponent < 1/2; progress near exponent 1 would imply Kakeya. Variant [N^0.51, N^0.52]: "a bound of cN may even hold" | The large-prime wall of #461 |
| [Filaseta–Ford–Konyagin–Pomerance–Yu](https://arxiv.org/abs/math/0507374) | Classes r(n) mod n for distinct n in (N, KN] leave uncovered density ≥ d_K (Erdős–Graham conjecture, proved) | Opposite direction: bounds the union above, not below |
| [arXiv 2607.10431](https://arxiv.org/pdf/2607.10431) (distinct multiples, Erdős–Pomerance #711) | Hall's theorem plus a smooth-number obstruction; proves the n^(1+o(1)) upper bound at every polynomial height | Closest framework to Conjecture Z |
| Koukoulopoulos–Maynard (Duffin–Schaeffer) | GCD graphs with iterative compression control overlaps of gcd-structured sets | Candidate method for overlaps when the lcm of two moduli exceeds t |
| Wang–Zahl (Kakeya in ℝ³, announced 2025) | Multi-scale induction, sticky case first | Analogy for the self-similarity demand |

The novelty of the results in sections 5–6 is unchecked. No literature on "distinct values of gcd(n+i, M)" or on Conjecture Z was found.

## 4. Core structural facts

Every argument in this notebook rests on six facts. A proof of #461 must use something beyond them, because a free-set fake object satisfies all six and still stacks.

1. **CRT freedom [Certain].** Choosing a residue class mod p^⌊log_p t⌋ for every prime p < t is realised by some n < lcm(1..t). So the worst case over n is a worst case over arbitrary residue patterns, and every window is an "integer window". This makes #461 combinatorial: no distribution-of-primes input is intrinsically required, and the parity barrier is not the obstacle. The only sieve input the routes below need is an upper bound, which is parity-safe.
1. **Fixed total [Certain].** Σ_y log s′(y) = Σ_{q ≤ t} log p · #{y : q | n+y} ≥ t log t − (γ + 1.04 + o(1))t, using Mertens' Σ Λ(q)/q = log t − γ + o(1) and ψ(t) ≤ 1.04t. Inside every sub-window of length L the same holds with L log L − CL. With capped powers the total is fixed from both sides to O(t).
1. **Repetition cap [Certain].** A value a appears at most ⌈t/a⌉ times, since equal values a at y and y′ force a | y − y′. A value ≥ t appears at most once, so rich values are distinct and D ≥ R. The sieve upper bound sharpens this to multiplicity ≤ (2+o(1))(t/a)/log(t/a) for a ≤ t^(1−δ).
1. **One-large-prime rule [Certain].** A poor position holds at most one prime above √t, because two such primes multiply to more than t. Two positions share at most one prime above √t, because y − y′ < t has at most one prime factor above √t.
1. **Forced residue counts [Certain].** For any modulus m ≤ t the window hits each residue class mod m ⌊t/m⌋ or ⌈t/m⌉ times, whatever n is. Hence the pairwise intersections of classes for primes ≤ √t are forced: |C_p ∩ C_q| = t/(pq) + O(1). Only moduli products above t are adversarial.
1. **Where 1 − log 2 comes from [Certain].** For numbers near t², at most one prime factor exceeds t. Σ_{t<p<t²} 1/p = log 2 with no overlaps, so the share that is t-smooth is ρ(2) = 1 − log 2 ≈ 0.307. The same constant appears as the universal rich share (about 0.27–0.33) in random-like windows. In the anchored window the slots for primes above t^a number exactly t·log(1/a), equal to their demand: zero slack at every level.

**Height inheritance [Certain].** The sub-window of a prime p = t^a in a window of height u has height (u − a)/(1 − a).

## 5. Rigorous theorems and lemmas

All items below were proven during the session and checked line by line. None yields #461 on its own.

**T1. Property 3 (small rich sets) [Certain].** If R ≤ √(t/log t), the rich set cannot absorb the overshoot, by the one-shared-prime rule plus Kővári–Sós–Turán. Pair-counting fake objects use 100% of pairs; real arrangements use 2–26%.

**T2. Weighted Cauchy–Schwarz (Chen-style switching) [Certain].** D ≥ R + Σ_{poor y} s(y)/(2t). Proof: weight y by s(y)/t; the weight of each value class is m(a)·a/t ≤ 2.

**T3. Counting inequality [Certain].**

```
D \ge R + \frac{t-R}{\exp\big((1.62\,t + O)/(t-R)\big) + 1}
```

Proof: the poor shortfall is Σ_poor log(t/s) = t log t − Σ log s′ + O ≤ 1.62t + O. A poor value a repeats at most t/a + 1 times. Then apply Jensen with the convex function 1/(e^x + 1) on x ≥ 0. Powers above t inflate the total and O equally, so they cancel. *Consequence:* a counterexample needs R/t → 0 and O/t → ∞ simultaneously.

**T4. Elementary √t bound [Certain].** D ≥ c√t for all n, t.

- R rich positions hold capped mass at most Σ_q log p·min(R, ⌈t/q⌉) ≤ t log R + O(t).
- k distinct poor values carry at most (t − R)·log(4k), by the repetition cap and concavity.
- So Rk ≥ ct and D ≥ R + k ≥ 2√(ct).

The loss is the capture step, which is tight only if R points contain whole classes of all moduli above t/R. Counting primes with a poor point gives D ≥ R + π(t/R) − π(√t), also about √(t/log t).

**T5. Bounded height [Certain].** D ≫ t·log log t/(u log t) for n ≤ t^u.

**T6. Union near √t [Certain].** For any residues, the union of the classes of primes in (√t, √(t log t)/2] has size at least (1−o(1))·t·log log t/log t. Bonferroni with pair count ≤ π(X)².

**T7. Buchstab decomposition [Certain].** D = D_0 + |U2| + Σ_p D_p^(1). Each D_p is a sub-window of length t/p consisting of consecutive integers N+k; values with different large primes are distinct.

**T8. Anchor-deficiency bound ("lemma (ii)") [Certain].** Fix any anchor x*. Let δt be the size of the union of positions touched by classes that miss x*: each such class's own points, plus the positions whose offset d is divisible by that modulus.

```
D \ge \frac{(1-\delta-O(1/\log t))\,t - 1}{2}
```

Proof: an untouched y = x* + d has s(y) = |d|, and each value |d| arises from ±d only. The O(1/log t) accounts for real prime powers p^(K+1) beyond the cap.

**T9. Small-prime anchoring theorem [Certain].** Suppose n + x* is divisible by p^⌊log_p t⌋ for every prime p ≤ z. Then D ≥ ½·#{d ≠ 0 in the window offsets : d is z-smooth}, for any placement of primes above z.

Proof: for z-smooth d, every aligned class contains y exactly when its prime power divides d. Let w be the z-smooth part of s(y). Then |d| = ∏ p^min(v_p(w), ⌊log_p t⌋), because v_p(d) ≤ ⌊log_p t⌋. So the value determines d up to sign, whatever extra large-prime factors appear. This holds for true integers, not only the capped model. More generally D ≥ (|Σ_z| − |touched ∩ Σ_z|)/2, with only small primes required to align. With z = √t this gives D ≥ (ρ(2)/2 − o(1))t ≈ 0.153t.

**T10. D ≥ D_z for every z [Certain].** A value determines its own capped z-smooth part.

**T11. Exact reformulation of D_z [Certain].** Let M = ∏_{p≤z} p^⌊log_p t⌋. Then D_z(n) = #{g | M : the interval J_g = ((n+1)/g, (n+t)/g] contains an integer coprime to P_g}, where P_g = ∏{p ≤ z : v_p(g) < ⌊log_p t⌋}. In the anchored window, J_g contains ±1 exactly when g ≤ ⌊t/2⌋, so the anchored D_z = Ψ(⌊t/2⌋, z) + 1.

**T12. Jacobsthal bound [Certain, but too weak].** By Iwaniec's j(P) ≪ (log P)² bound, every z-smooth g ≤ t/(Cz² log² z) occurs. Optimising z gives D ≥ t·exp(−C√(log t log log t)), which is weaker than t/log t.

**T13. Variance identity [Certain as computed; algebra exact].** t·Var(log s′) equals the pair-mass at rich positions (pairs q, q′ with qq′ > t) plus a rounding error E. E was measured in [−6, +0.5] while the variance reached 10⁵. Variance is the wrong statistic, though: the anchored window has variance about t from its single lcm point.

## 6. Reductions and sufficient conditions

Each statement below implies #461, given the theorems in section 5. Only Conjecture Z avoids the large-prime Kakeya wall.

| Sufficient condition | Why it suffices | Status |
|---|---|---|
| **Overshoot lemma (OL):** R < εt ⇒ O ≤ Ct | T3 | Open. In real windows the adversary reaches O ≈ 1.0–1.8t; the single-point lcm floor is ≈ t. Free sets get excess ≈ 0.2·t·log t, so OL needs the strays of real windows |
| **Stack bound:** classes inside the pile or vacated slots force pile excess ≤ Ct | Feeds OL | Open; reshuffle-chain searches found nothing above ≈ 1.4t |
| **Union lemma:** one class per prime in (√t, t] has union ≥ δt | D ≥ min(1, c̄)·|U| (accounting identity), plus a sub-window lemma | Open. Implied by a cN version of Green's #43 variant. Exact minimum 0.16–0.30t (t ≤ 100); annealed 0.24–0.29t (t ≤ 30,000), rising |
| **Sub-window lemma:** c̄ = Σ_p D_p / Σ_p (poor points) ≥ c₀ | Same identity | Open; measured 0.49–0.83 |
| **Route B (largest-prime partition):** Σ_{q>t^ε} O_q ≤ K·t·log(1/ε) | D ≥ R + S·g((C t log(1/ε) + Σ O_q)/S), and S ≥ t − R − 2t/log(1/2ε) by the large sieve | Open; measured 0.17–0.85t. The only rigorous bound loops back to OL |
| **Ramaré reduction:** Σ_{p∈I} D′_p ≥ c·Σ P′_p for I = (t^ε, √t] | D ≥ R + ε·Σ_{p∈I} D′_p, since poor values have ω_I ≤ 1/ε; uncovered positions ≤ η(ε)t by the large sieve | Reduction rigorous. As a recursion it loses ε per level, so it's dead standalone. Ratio measured 0.33–0.68 |
| **Lemma (i):** R ≥ c·min(δ,1)·t, with δ measured from the best anchor (union measure) | With T8, D ≥ c/(2c+1)·t | Data c ≥ 0.15–0.17. **But (i) implies the union lemma** (Kakeya-type) while #461 doesn't need it in that regime (T9), so it's the wrong target |
| **Conjecture Z:** D_z ≥ c·Ψ(⌊t/2⌋, √t) | T10 gives D ≥ c·ρ(2)/2·t ≈ 0.146t at c = 0.95 | Exact for t ≤ 100; ratio 0.952–0.957 for t = 1,000–6,000 |

### Why everything funnels to stacking

Residues of primes in (√t, t] are free and independent (fact 1). The only facts available about them are their class sizes and the one-shared-point rule (fact 4). Pair counting can't see beyond exponent 1/2: the pair budget is about t²/log² t, while the near-optimal small unions use only about 0.65t meeting pairs. Erdős–Pomerance's n^(3/2)/√log n bound for #860 is exactly this Cauchy–Schwarz.

### Conjecture Z in detail

- **Statement:** for z = √t and all n, the number of distinct capped z-smooth parts of n+1..n+t is at least c·Ψ(⌊t/2⌋, z).
- **Why it is cleaner [Likely]:** only primes ≤ √t appear, so every pairwise class intersection is forced (fact 5). The adversary acts only where two z-smooth moduli a, a′ with lcm > t meet, a gcd-structured overlap problem of Duffin–Schaeffer type.
- **Where the linear content lives [Certain as computed]:** the sieve (fundamental lemma) makes every z-smooth g ≤ t^(1−δ) occur, but there are sublinearly many such g. The linear part is g in [t/K, t], where J_g has bounded length.
  - Random n misses about 64% of g in (t/4, t/2], yet has more distinct values (799–811 against 735 at t = 3,000), largely from values above t.
  - So Z is a global counting statement, and z = t^ε is not easier.
- **Exact form false:** anchored is optimal only up to t = 100. Exactly recounted, at t = 1,000 it is beaten by 1 value and at t = 3,000 by 17.

## 7. Computational evidence

**Every computation supports D ≥ ct with c around 0.3–0.43, but sizes reach only t ≤ 30,000 (log t ≈ 10).** Treat trends as [Guessing]. The model assigns one residue per prime power ≤ t (CRT-realisable). The scripts were not preserved.

### Window types (D/t, rich share R/t)

| Window | t | D/t | R/t | Notes |
|---|---|---|---|---|
| Anchored | any | 0.500 | ≈0 | Values are distances |d|; the exact small-t minimiser, t/2 + 1 |
| t² window (n = t²) | 10⁵ | 0.535 | 0.282 | Height 2. Buchstab split: D0 0.117 + U2 0.198 + ΣD_p 0.220 |
| Random residues | 3,000 | 0.640 | 0.412 |  |
| Greedy height-2 copy | 10⁶ | 0.452 | 0.330 | D−R falls 0.167 → 0.122 from t = 10⁴ to 10⁶ |
| D-minimiser (annealing) | 10,000 | 0.428 | 0.300 | Poor distinct 0.128t; value 1 appears 691 times |

### D-minimisation trend

| t | 200 | 500 | 1,500 | 5,000 | 10,000 |
|---|---|---|---|---|---|
| min D/t found | 0.465 | 0.428–0.458 | 0.431 | 0.426 | 0.428 |

Two fits are both consistent: D/t ≈ 0.36 + 0.54/log t, or (log t)^(−0.18). The rich share stays flat at about 0.30, which favours a floor near R.

### Rich-capped minimisation (t ≤ 3,000)

- With R ≤ 0.05t or R ≤ 0.10t, nothing beat D = 0.500.
- With R ≤ 0.20t, D ≈ 0.49.
- Unconstrained, D ≈ 0.43 with R ≈ 0.30.

There is a sharp gap: no intermediate configurations exist.

### Overshoot with R ≤ 2% (t = 1,000–30,000)

- Greedy: 1.10–1.19t. Annealed: 1.19–1.50t.
- Reshuffle chains: 1.05–1.41t.
- All primes movable: 1.01–1.06t.
- Free-set excess (no window constraint): 1.35t → 1.98t (t = 1,000 → 9,000), about 0.2·t·log t.
- Realising that excess in a window forces R ≈ 0.27–0.32.

### Overshoot decomposition (D-minimiser, t = 3,000)

- Total 2.71t, of which 2.19t sits on positions with two or more large primes.
- 0.46t sits on single-large-prime positions (only 0.09t inside their sub-windows).
- 0.06t sits on positions with no large prime.

### Union lemma

- **Exact minimum (CP-SAT):** 0.30, 0.20, 0.225, 0.16, 0.203, 0.225, 0.24 × t for t = 20, 30, 40, 50, 64, 80, 100. Up to t = 256, about 0.22–0.24.
- **Annealed:** 0.24–0.29t up to t = 30,000. Greedy reaches 0.285 → 0.313 up to 10⁶.
- **Near-optimal structure:** random-like. Density is uniform, including mod 2, 3, 5; multiplicities run 1–8 (mean ≈ 2.4); about 0.65t meeting pairs; no anchor.

### Structure versus randomness (t = 3,000, union deficiency δ to the best anchor)

| Window | δ | R | D |
|---|---|---|---|
| 2% of primes un-anchored | 0.015 | 0.009 | 0.506 |
| 10% un-anchored | 0.143 | 0.077 | 0.545 |
| 30% un-anchored | 0.656 | 0.270 | 0.629 |
| Prime 2 moved | 0.995 | 0.167 | 0.625 |
| Two anchors | 0.71–0.73 | 0.24–0.25 | 0.64 |
| Reshuffle-annealed (R ≤ 2%) | 0.024 | 0.020 | 0.517 |
| D-minimiser | 0.985 | 0.299 | 0.432 |

The exact CP-SAT optimum (only large primes moved, small primes anchored) gives R/δ ≥ 0.15–0.33.

### Conjecture Z

| t | z | Exact min over all n of D_z | Ψ(⌊t/2⌋, z) + 1 |
|---|---|---|---|
| 20 | 4 | 8 | 8 |
| 30 | 5 | 12 | 12 |
| 40 | 6 | 15 | 15 |
| 50 | 7 | 20 | 20 |
| 64 | 8 | 24 | 24 |
| 80 | 8 | 27 | 27 |
| 100 | 10 | 32 | 32 |

| t | z | Best adversary | Anchored | Ratio |
|---|---|---|---|---|
| 1,000 | 31 | 259 | 272 | 0.952 |
| 3,000 | 54 | 702 | 735 | 0.955 |
| 6,000 | 77 | 1,354 | 1,415 | 0.957 |

Other checks:

- Freezing small primes at the anchor and minimising over large primes gave D = 0.473t (z = √t) and 0.449t (z = t^(1/3)), above T9's guarantees of 0.244t and 0.100t.
- D_z in scattered windows: 0.255–0.271 (z = √t), 0.110–0.112 (z = t^(1/3)), 0.062–0.064 (z = t^(1/4)).

### Other measured facts

- **Sub-window ratios** at t = 10⁶: 0.805, 0.855, 0.920, 0.959 for a = 0.5, 0.6, 0.7, 0.8.
- **Moving one large prime** off the anchored window turns 98–99.8% of its new points rich.
- **Rich among positions with exactly one large prime:** 0.54 in the minimiser, against 0.30 in the t² window.

## 8. Disproof attempts

**No construction came close; the evidence favours #461 being true.** By T3, a counterexample must have a tiny rich set (R = o(t)) carrying overshoot O/t → ∞. In every construction tried, getting one of these costs the other.

1. **Greedy "fake height-2" windows.** Large primes are placed at the class of maximum overlap. D levels off near 0.45 and R rises to 0.33.
1. **Excess catching.** Annealing finds a 2% set catching about 1.35–2.3t of large-prime mass. Aiming all large primes at it gives R ≈ 0.26–0.32, because the strays turn rich.
1. **Reshuffle chains.** These let the rich budget be exceeded temporarily, so slots can be vacated and refilled. Overshoot stays at 1.05–1.41t.
1. **Direct D-minimisation from anchored, t² and random starts.** The minimum is about 0.428 at t = 10,000. The minimiser's strategy is to pile large primes onto about 35% of positions and let 65% (no large prime) carry tiny repeated values. R stays at about 0.30.
1. **D-minimisation with R capped.** It cannot go below 0.50 when R ≤ 10%.
1. **Two-anchor and split constructions** (by prime size, parity of index, p mod 4). These give R = 0.24–0.34.
1. **Algebraic and rational residue rules** (r_p ≡ A/B mod p, a common anchor A, polynomial rules). These reduce to anchoring or to about independent placement; the union is about 0.5t under independence.
1. **Perfect reshuffles (CP-SAT).** With zero extra rich numbers, the large-prime union deficiency is only 0.01–0.02, so no perfect permutation of primes among slots exists at t ≤ 200.

### Why constructions fail (the mechanism)

- **Sub-window fixed total [Certain].** A prime p's class is t/p consecutive integers N+k. Its forced small-prime mass is about (t/p)·log(t/p), so its points sit near the rich threshold. Their values p·b cannot repeat much.
- **Self-similar demand [Likely].** To collapse D, the rich set must absorb a growing overshoot inside the sub-window of most primes above √t, at every scale t/p.
- **Zero slack [Certain].** In the anchored window, slots for primes above t^a equal their demand, t·log(1/a), at every level. Any deviation either reshuffles primes among vacated slots or creates rich numbers.

**Remaining room for falsity [Guessing]:** a structured Besicovitch-type construction whose effect shows only far beyond searchable sizes.

## 9. Methods tried and verdicts

**About fifteen frames were tried. Five produced lasting results: the counting inequality, anchoring, the small-prime backtrack, the Ramaré counting device, and the structure-versus-randomness data.** Many "routes" shared ingredients and were really one route.

| Method | Translation to #461 | Verdict |
|---|---|---|
| Property 3 / Kővári–Sós–Turán | Small rich sets can't absorb overshoot | Proven for R ≤ √(t/log t) only |
| Pair-counting / incidence | Catch I/m ≈ 1.9, 2.9, 4.0 grows with t | Dead: the fake object uses all pairs |
| Variance identity | Few rich ⇒ narrow log s | Dead: the anchor's lcm point dominates the variance |
| Buchstab recursion / scale induction | D ≥ R + Σ_p D_p | Closes only for sub-windows; leaks on stacking |
| Symmetrisation / coalescence | Monotone moves toward the anchor | Dead: single-prime moves trap 280/300 to 300/300 starts; walks aren't monotone |
| Lemma H (half-loss) | Each sub-window loses at most half | Probably false asymptotically (worst ratio 0.502 at a single size) |
| Parity-breaking / Matomäki–Radziwiłł | Short-interval smooth numbers | Not the obstacle (fact 1); only typical windows |
| Chen switching | Collision energy | Reduces to T2 |
| Maynard–Tao weights | Weight positions by 1/multiplicity | Reduces to T3 |
| Sum-product | Covering by D progressions | Weak: D ≥ t^0.21 |
| Polynomial method (Dvir) | Classes as hyperplanes under CRT | Dead: [1,t] isn't a subspace |
| Entropy/energy decrement, pigeonhole over scales | Find a clean scale | Dead alone: the total overshoot can be about t log t |
| Zhang smooth moduli | Factored moduli pq | Parked |
| Erdős-discrepancy structure-versus-randomness | Anchored vs random dichotomy | Strong data; reduces to lemma (i), which is Kakeya-hard |
| Ramaré identity (Matomäki–Radziwiłł) | Weights 1/ω_I remove overlap loss | Rigorous reduction; recursion loses ε per level |
| Wang–Zahl sticky induction | The anchored window is sticky | Sticky case proven by T8; the rest is lemma (i) |
| Duke–Friedlander–Iwaniec / Kloosterman fractions | Classes meet iff {r_p·q̄/p + r_q·p̄/q} < t/(pq) | Exact reformulation; pairwise information can't separate anchoring from stacking, so dead for the full lemma |
| Green–Tao transference | Dense model = independent placement | Absorbed into the dichotomy |
| Largest-prime partition (route B) | No union needed; large sieve | Rigorous; the remaining sum loops to OL |
| **Small-prime backtrack** | Anchor small primes only; D ≥ D_z | Produced T9–T11 and Conjecture Z |
| Jacobsthal / Iwaniec | Every small g occurs | Too weak (T12) |
| Hall's theorem / distinct multiples | Match g → values divisible by g | Full version fails (forum, t = 38); a partial or fractional version is the leading candidate for Z |

### Historical pattern applied

- **Prove the lemma directly** when it is about as strong as the problem and a new method is in hand: Wiles (modularity), Perelman (Ricci flow), Koukoulopoulos–Maynard (GCD graphs).
- **Backtrack** when the lemma is strictly stronger than needed and at least as hard as a known open problem: Maynard vs level of distribution, cap sets via slice rank, Dvir's Kakeya, Chen's weakened target.
- Lemma (i) and the union lemma are the backtrack case. Conjecture Z is the result of backtracking.

## 10. Errors made and corrected

Eighteen errors were caught; each row says what it affected. Check any inherited number against this table.

| Error | Correction | Effect |
|---|---|---|
| Treated a five-route convergence as strong evidence of the core | Routes shared ingredients, so they were one route | Led to the ingredient-audit rule |
| "A random set is the worst case" | Undermined by the FGKMT literature | Dropped |
| Brun–Titchmarsh caps the non-smooth share at 2 log 2 | The bound is 2h/log h, off by a factor of 4–6 | Corrected bound |
| Presented J = D − D_0 as a new bound | It is an identity | Not a result |
| Lemma H from a single size (0.502) | Violated the asymptotics check; probably false at the t² window | Deferred |
| Claimed height 2 needs an open parity-barrier result | Friedlander–Lagarias 1987 already gives it; #461 holds for n ≤ t^(2+δ) | Open range is n ≥ t^(2+δ) |
| Misread Friedlander–Lagarias's c1* as giving n ≤ t⁵ | Croot's statement gives only a tiny extension | Corrected |
| Variance error term as the target | Anchored variance ≈ t; the repaired target is the overshoot lemma again | Renaming |
| Lemma (ii) proof ignored prime powers beyond the cap | Adds O(1/log t) to the deficiency | T8 restated |
| "c ≈ 0.07 stable" from a formula on old runs | Was an upper bound only; claim of stability overstated | Superseded below |
| Deficiency weighted as Σ (2t/q + 2) | The proof uses the union of touched positions; the solver stacked 20 primes above t/2 on one point | c revised to ≥ 0.15; the "reshuffle threat" retracted |
| CP-SAT model lacked an upper bound on touched indicators | Gave δ ≈ 1; fixed before any conclusion | None |
| Discarded lemma (i) because of reshuffles | Wrong reason; the real reason is that (i) implies the union lemma | Reasoning corrected |
| Mass-contradiction attempt for D = o(t) | Minimised instead of maximised poor mass; no contradiction | Not stated as a result |
| "D_z adversary can't beat anchored" | Beats it by about 4.5% from t = 1,000 (verified by CRT recount) | Exact form of Conjecture Z false; constant form stands |
| Prime-2 move predicted to give R ≈ 0 | Shifted 2-power classes give R = 0.167 | Data corrected |
| Overshoot growth read from 3–4 sizes | Labelled [Guessing] | No claim depends on it |
| Several sizes used too few annealing moves | t = 30,000 results are lower bounds only | Noted |

## 11. Open questions and how to pick this up

**Start with tasks 1 and 2.** The rest depends on them.

1. Reconstruct the Erdős–Graham t/log t proof (check the Erdős–Graham 1980 monograph *Old and new problems and results in combinatorial number theory*), and find exactly where it loses log t. T4 only reaches √t; their argument must beat the capture step.
1. Prove Conjecture Z at any constant: D_z ≥ c·Ψ(⌊t/2⌋, √t). Leading tool: a fractional or partial Hall's-theorem argument for the matching (z-smooth g ≤ t/2) → (values divisible by g), as in [arXiv 2607.10431](https://arxiv.org/pdf/2607.10431). Second tool: GCD-graph compression for meetings of z-smooth moduli whose lcm exceeds t.
1. Test Conjecture Z at larger t (beyond 6,000) with stronger adversaries, and track the ratio to Ψ(⌊t/2⌋, z) + 1 (currently 0.952–0.957).
1. Settle exactly where anchored optimality of D_z first fails (between t = 100 and 1,000), and inspect the structure of the beating residues.
1. Write T8, T9 and T11 as a short standalone note and check their novelty, especially "distinct gcd(n+i, M)".
1. Union lemma: find out whether it is equivalent to, implied by, or weaker than Green's Problem 43 variant [N^0.51, N^0.52] with a cN bound.
1. Show the reduction to a sieve or smooth-numbers expert.

### Guidance for whoever continues

- **Think in residue patterns, not in integers.** CRT makes every pattern realisable, so worst-case arguments must hold for arbitrary residues of primes above √t.
- **Never build on a lemma that only counting supports.** Free-set fake objects satisfy every counting ingredient and still stack. Any proof needs an ingredient about where multiples sit: sub-window fixed totals, anchoring, or forced residue counts for moduli ≤ t.
- **Avoid targets that control large-prime stacking.** Lemma (i), OL, the stack bound and the union lemma all contain a Kakeya-type core. Prefer statements only about primes ≤ √t (Conjecture Z).
- **Computation:**
  - Use the exact CP-SAT and exhaustive-over-n checks to kill ideas.
  - Treat trends from t ≤ 30,000 as [Guessing].
  - Measure deficiency as a union of touched positions, never a weighted sum.

### Sources

- [Erdős Problem #461](https://www.erdosproblems.com/461) and its [forum thread](https://www.erdosproblems.com/forum/thread/461)
- [Ben Green, 100 Open Problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) (Problem 43)
- [Filaseta–Ford–Konyagin–Pomerance–Yu, Sieving by large integers and covering systems](https://arxiv.org/abs/math/0507374)
- [Long intervals without distinct multiples of the first n positive integers (arXiv 2607.10431)](https://arxiv.org/pdf/2607.10431)

## AI use

The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

# Exact-arithmetic verification, sharpened threshold (Erdős #1141)

Every decision below is made in `fractions.Fraction`/integer arithmetic. Logarithms enter only through certified rational bounds from log z = 2·Σ u^(2i+1)/(2i+1), u = (z−1)/(z+1), with tail ≤ u^(2m+1)/((2m+1)(1−u²)) (`exact1141.log_bounds`).

**Result.** Assuming GRH for L(s, χ_D) with D > 0 a fundamental discriminant (RH for ζ is *not* used), no n ≥ 1,499,758,878 is good. The old search (`../code/s.c`, to 1.18·10¹²) covers everything below, so it is now about 790× more than needed.

## Corrections to the earlier version
- C1(2¹¹) = 0.047 (Lippmann–McGown Table 1) is a typo in that table: their own formula (1) gives C1 = γ + 2 − log 4π + 1.84/√X0 = 0.0869 at X0 = 2¹¹. The table agrees with the formula only at X0 = 10 and 16.
- The C2 values used before are the m0 = 2¹¹ column read down the X0 rows (Table 3 has rows X0, columns m0). That error is conservative. Here formula (5) is used with m0 = f, which gives C2·log f = (2/3)(1 + 2/√X0 + 3/X0^{3/2})(log f + 5/3) + (1 + log X0)/√X0.
- The C1 term is no longer used at all: Σ_{m≤x} Λ(m)(1 − m/x) is a finite exact sum (`T0_lower`), and the tail uses Chebyshev's ψ(t) ≥ (t−2)log 2 − log(t+1).

## Lemmas (as checked)
**A (GRH for χ_D).** Let n > 4 be even and not a square, f = |D| ≤ 4n, ω = ω(n), s ≥ 5, x = s², X0 = s² − 1. If χ(p) = −1 for every prime p ≤ x with p ∤ 2n, then
T0(x) − 2ω·log x − s·B − E(s) ≤ 0,
where T0(x) = Σ_{m≤x} Λ(m)(1 − m/x), E(s) = 2Σ_{m≤s} Λ(m)(1 − m²/s²), and B = (2/3)(1 + 2/(s−1) + 3/(s−1)³)(log 4n + 5/3) + (1 + log x)/(s−1).
Proof: take T = Σ Λ(m)(χ0(m) + χ(m))(1 − m/x). The upper bound is E + ω log x, since only even powers of p ∤ 2n survive and primes dividing 2n contribute at most log x each. The lower bound is T0 − ω log x − sB, by LM Prop. 1(2) with m0 = f.

**B (no slack lost to n − k² = p).** Let p ≤ X be an odd prime with p ∤ n and n ≡ r² (mod p). Take K' = ⌊√(n − X − 1)⌋, and let r1 be the odd residue mod 2p with r1 ≡ r (mod p). The progression {t ∈ [−K', K'] : t ≡ r1 (mod 2p)} has at least ⌊(2K'+1)/(2p)⌋ terms. For any term with gcd(t, n) = 1, k = |t| is coprime to n, satisfies k² < n and p | n − k², and has n − k² ≥ X + 1 > p, so n − k² is composite. (t ↦ −t swaps the classes k ≡ ±r.)

**C (exact Jacobsthal-type count).** J1(c) is the least L such that any L consecutive terms of a progression whose difference is coprime to a set S of ≤ c odd primes contain a term coprime to S. Values: J1 = 1,2,3,5,7,11,13,17,20,23,29,33,37,45 for c = 0..13. These are computed exactly by `maxcov.c`, which is cross-checked against brute force in `bf.py`. Reduction: a prime ≥ L covers at most one term; adding a prime < L to a set that leaves a term uncovered raises the optimal cover by ≥ 1; so only the s = min(c, π_odd(L)) subsets of odd primes < L need checking. For c > 13, Legendre's sieve with a small/large split (`sweep3.legendre_lb`) is used.

## Coverage
| range | script | result |
|---|---|---|
| [1,499,758,878, 10³⁰] | `final_sweep.py` | 6411 intervals, 6319 of them at or above the threshold, none of those failing |
| [10²⁹, 10⁵⁰⁰] | `block_sweep.py` | 636 blocks, 0 failures |
| n ≥ 10⁵⁰⁰ | hand argument below | |

**Tail n ≥ 10⁵⁰⁰.** Write λ = log 4n ≥ 1152.6, s = ⌈2.3λ⌉ and W = max{w : w! ≤ n}. Then ω(n) ≤ W, and W(log W − 1) ≤ λ with W ≥ 253, so W ≤ 0.221λ.
- Lemma A: F ≥ 0.05671·s² − 4.47·s − 0.385·s·log s − O(√s·log s) > 0. This uses T0 ≥ (log 2)(x−2)²/(2x) − log(x+1), the bound (2/3)λs ≤ 0.28986·s², and E ≤ 4 log 2·(s + (√s + 1)·log₂ s), which follows from primorial ≤ 4^y.
- Count: ∏_{i=2}^{c+1}(1 − 1/p_i) ≥ 1/(2c+1), because p_i ≥ 2i − 1. So survivors ≥ L1/(2c+1) − 2^c, and it suffices that 0.3468λ > 2·log(2.3λ + 1) + log(0.442λ) + 1.4. That inequality has margin 376 at λ = 1152.6, and its left side grows faster than its right.

Below the threshold everything rests on the exhaustive search.

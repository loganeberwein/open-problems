# Erdős #1141 — analytic chain in Lean, v3

> **Status 2027-01-01: compiles and is machine-checked.** All four files build with Lean v4.38.0-rc2 on macOS 12 (Intel). `#print axioms` on each of the 91 named declarations, and on GRH's `LFunction_eq_zero_re`, reports exactly `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `native_decide` or extra axiom.

What this does **not** cover: the exact sweeps, the threshold 1,245,325,849, Lemmas B and C and the exhaustive search are not in Lean, so #1141 as a whole is not Lean-verified.

Trust note: the GRH library (riemann-hypothesis cd181234) was compiled from source on the checking machine. The Mathlib and TauCeti compiled files came from their publishers' caches, so they were kernel-checked there and not re-checked here.

Build with one Lean process at a time (about 12 hours on 2 cores, mostly GRH):

```
lake exe mathlib/cache get && python3 build_serial.py
```

**No `sorry` remains in any file** (each `grep sorry` hit is a comment).

## What v3 does
Lippmann–McGown Prop. 1(2) is no longer used. It is replaced by `fejer_lower_bound`, proved here from Alpöge's GRH (`LFunction_eq_zero_re`), TauCeti's Hadamard factorization, and Mathlib:

> For χ even, real, primitive, χ ≠ 1 mod N, and x > 1:
> Σ_{n≤x} Λ(n) χ(n) (1 − n/x) ≥ −(√x + 1/x)·((2/3) log N + 13/10) − log x.

`lemmaA_input` turns this into the form the paper's Lemma A uses (x = s²).

## Files (dependency order)
| File | Contents |
|---|---|
| `Numeric.lean` | log π ∈ [57/50, 4/3]; Re ψ(3/4) ≤ −1; ζ(3/2) ≥ 12/5 and Σ log n·n^{−3/2} ≤ 23/5 (sum–integral comparison); Σ Λ(n)n^{−3/2} ≤ 2 (via L(Λ) = L(log)/L(1)) |
| `Perron.lean` | `perron_fejer`, `perron_pole` by Mellin inversion |
| `Basic.lean` | upstream aliases; `zeros_re_eq_half` (GRH transfer); `inv_norm_mul_le`; `abs_re_logDeriv_LFunction_three_halves_le`; `summable_bach`; `bach_bound` (≤ (2/3) log N + 13/10) |
| `Explicit.lean` | `perron_logDeriv_hadamard` (interchange lemma); `perron_double` (Mellin of u − 1 − log u); `gamma_term` (Hadamard for 1/Γ(s/2+1)); `fejerSum_eq_integral`; `explicit_formula_fejer`; `fejer_lower_bound`; `lemmaA_input` |

## The interchange lemma
For entire f of order ≤ 1 with f(0) ≠ 0 and every zero satisfying Re ρ + 1 ≤ c, 2 Re ρ ≤ c and ρ ≠ −1:
∫ logDeriv f(c+it) K(t) dt = 2π[B(1 − 1/x) + Σ_ρ m_ρ (x^ρ − 1/x)/(ρ(ρ+1))], with K(t) = x^s/(s(s+1)).
- Domination: the ρ-term is ≤ m_ρ x^c √2 ‖ρ‖^{−3/2} [(1+(t−γ)²)^{−3/4} + (1+t²)^{−3/4}]. This uses ‖s−ρ‖² + ‖s+1‖² ≥ ‖ρ‖²/2 and 1/(AB) ≤ R^{−1/2}(A^{−3/2} + B^{−3/2}) when max(A,B) ≥ R.
- Summability: TauCeti `OrderLE.summable_divisor_mul_norm_rpow` with exponent 3/2.
- Interchange: Mathlib `integral_tsum_of_summable_integral_norm`. Integrability of the tsum is proved in `integrable_tsum_of_summable` via `lintegral_tsum`.
- Applied to L0 (c = 2) for the zeros, and to 1/Γ(s/2+1) (TauCeti `orderLE_inv_Gamma.comp_mul_add`) for the digamma term.

## Statement changes from v2
- `bach_bound`: constant (2/3) log N + 13/10 (was (2/3)(log N + 5/3)). It needs only Σ Λ(n)n^{−3/2} ≤ 2, and the threshold sweep was redone with it.
- `gamma_term`: the zero sum of 1/Γ(s/2+1) stays an abstract tsum. Each of its terms has real part ≤ 0 (`re_gamma_zero_term_nonpos`), so no multiplicities are computed.
- `constant_part_nonneg` is gone; the constants close by γ < 2/3 and log π ≤ 4/3.
- `fejer_lower_bound` and `lemmaA_input` hold for all x > 1 and s ≥ 2, for χ even, real, primitive and nonprincipal. Primitivity (`hχ`) is kept with `include hχ in`; without that line the proofs do not compile.
- New file `Numeric.lean`; root module `Erdos1141Analytic.lean`.

## Numerical inputs (stated and proved in `Numeric.lean`, compiled)
| Fact | Margin |
|---|---|
| log π ≥ 57/50 | true 1.1447 |
| log π ≤ 4/3 | true 1.1447 |
| γ < 2/3 | Mathlib `eulerMascheroniConstant_lt_two_thirds` |
| Re ψ(3/4) ≤ −1 | true −1.0858 |
| ζ(3/2) ≥ 12/5 | true 2.612 |
| Σ log n·n^{−3/2} ≤ 23/5 | true 3.93 |
| Σ Λ(n)n^{−3/2} ≤ 2 | true 1.505 |

`sweepC.py` (lower half) and `sweepD.py` (upper half, two parts) run the exact sweep for the 13/10 constant on [5·10^8, 10^500]; `sweepB_result.txt` has their output: 8050 intervals, all 913 failures below 1,245,325,849, so the threshold is 1,245,325,849.

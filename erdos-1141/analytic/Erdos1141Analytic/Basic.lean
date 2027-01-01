/-
Erdős #1141, analytic input: an explicit lower bound for the Fejér-weighted prime sum
  ∑_{n ≤ x} Λ(n) χ(n) (1 - n/x)
for an even, real, primitive, nonprincipal Dirichlet character χ, using GRH for Dirichlet L-functions
as proved in leanprover-community/riemann-hypothesis (`LFunction_eq_zero_re`).

Status of each declaration is recorded in its docstring:
  [upstream]  proved in TauCeti v4.38.0-rc2 (234714a1); re-exported here unchanged.
  [new]       proved here. This file has no `sorry`.
UNCHECKED: nothing in this file has been compiled (the Mathlib cache hosts were unreachable from
the machine where it was written). Names of upstream declarations were copied from the TauCeti sources at 234714a1.

Lean 4.38.0-rc2, Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0 (both via riemann-hypothesis cd181234).
-/
import Main
import Erdos1141Analytic.Perron
import Erdos1141Analytic.Numeric
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Hadamard
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros

open Complex TauCeti.LFunctions

namespace Erdos1141

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)

/-- The entire completion Λ₀(s) = (N/π)^{(s+κ)/2} Γ((s+κ)/2) L(s,χ) (TauCeti's normalization). -/
noncomputable abbrev L0 : ℂ → ℂ := (dirichletData χ hχ).entireCompletion

/-- Multiplicity of a zero of Λ₀, as a real number. -/
noncomputable abbrev mult (ρ : ℂ) : ℝ :=
  ((MeromorphicOn.divisor (L0 χ hχ) Set.univ ρ).toNat : ℝ)

/-- The zero set of Λ₀ (support of its divisor). -/
abbrev Zeros : Set ℂ := (MeromorphicOn.divisor (L0 χ hχ) Set.univ).support

/-! ## Step 4: order-one growth [upstream] -/

/-- [upstream] `dirichletData_entireCompletion_orderLE_one`: Λ₀ has growth order at most 1. -/
alias step4_orderLE_one := dirichletData_entireCompletion_orderLE_one

/-! ## Step 5: Hadamard factorization [upstream] -/

/-- [upstream] `dirichletData_entireCompletion_hadamard` (specializes `finite_order_hadamard`). -/
alias step5_hadamard := dirichletData_entireCompletion_hadamard

/-! ## Step 6: partial fractions and Re B_χ = -∑ Re(1/ρ) [upstream] -/

/-- [upstream] Λ₀'/Λ₀(s) = B_χ + ∑_ρ m_ρ (1/(s-ρ) + 1/ρ), with B_χ = Λ₀'/Λ₀(0). -/
alias step6_partialFractions := logDeriv_dirichletData_entireCompletion_eq_add_tsum

/-- [upstream] Re B_χ = -∑_ρ m_ρ Re(1/ρ). -/
alias step6_re_B := re_logDeriv_dirichletData_entireCompletion_zero

/-- [upstream] Re Λ₀'/Λ₀(s) = ∑_ρ m_ρ Re(1/(s-ρ)) (no constant), off the zeros. -/
alias step6_re_logDeriv := re_logDeriv_dirichletData_entireCompletion_eq_tsum

/-! ## GRH transfer -/

/-- [new, complete proof, unchecked] Every zero of the entire completion lies on Re s = 1/2.
Uses: `AnalyticAt.apply_eq_zero_of_divisor_ne_zero`, `re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero`,
`dirichletData_entireCompletion_eq_zero_iff` (TauCeti), `LFunction_eq_zero_re` (riemann-hypothesis).
STATEMENT CHANGE: the hypothesis `χ ≠ 1` is not needed and was dropped. -/
theorem zeros_re_eq_half {ρ : ℂ} (hρ : ρ ∈ Zeros χ hχ) : ρ.re = 1 / 2 := by
  have h0 : L0 χ hχ ρ = 0 :=
    ((dirichletData_hasMeromorphicContinuation χ hχ).analyticAt_entireCompletion ρ
      ).apply_eq_zero_of_divisor_ne_zero hρ
  have hre := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ h0
  have hL : χ.LFunction ρ = 0 := (dirichletData_entireCompletion_eq_zero_iff χ hχ hre.1).mp h0
  exact LFunction_eq_zero_re N χ ρ hre.1 hre.2 hL

/-! ## Step 7: Bach's bound -/

/-- [new, complete proof, unchecked] On the critical line, 1/‖ρ(ρ+1)‖ ≤ (4/3)·Re(1/(3/2 - ρ)).
With ρ = 1/2 + iγ: Re(1/(3/2-ρ)) = 1/(1+γ²), ‖ρ‖²‖ρ+1‖² = (1/4+γ²)(9/4+γ²) ≥ (9/16)(1+γ²)².
Uses: `Complex.sq_norm`, `Complex.normSq_add_mul_I`, `Complex.inv_re`, `pow_le_pow_iff_left₀`. -/
theorem inv_norm_mul_le {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    1 / ‖ρ * (ρ + 1)‖ ≤ (4 / 3) * (1 / ((3 / 2 : ℂ) - ρ)).re := by
  set γ := ρ.im with hγ
  have hρ' : ρ = ((1 / 2 : ℝ) : ℂ) + γ * I := by
    apply Complex.ext <;> simp [hρ, hγ]
  have hn1 : ‖ρ‖ ^ 2 = 1 / 4 + γ ^ 2 := by
    rw [hρ', Complex.sq_norm, normSq_add_mul_I]; norm_num
  have hn2 : ‖ρ + 1‖ ^ 2 = 9 / 4 + γ ^ 2 := by
    rw [show ρ + 1 = ((3 / 2 : ℝ) : ℂ) + γ * I by rw [hρ']; push_cast; ring,
      Complex.sq_norm, normSq_add_mul_I]; norm_num
  have hre : (1 / ((3 / 2 : ℂ) - ρ)).re = 1 / (1 + γ ^ 2) := by
    rw [show (3 / 2 : ℂ) - ρ = ((1 : ℝ) : ℂ) + (-γ) * I by rw [hρ']; push_cast; ring,
      one_div, inv_re, normSq_add_mul_I]
    simp
  rw [hre, norm_mul]
  have hprod : (3 / 4) * (1 + γ ^ 2) ≤ ‖ρ‖ * ‖ρ + 1‖ := by
    have hsq : ((3 / 4) * (1 + γ ^ 2)) ^ 2 ≤ (‖ρ‖ * ‖ρ + 1‖) ^ 2 := by
      rw [mul_pow, hn1, hn2]; nlinarith [sq_nonneg γ, sq_nonneg (γ ^ 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hpos : 0 < (3 / 4) * (1 + γ ^ 2) := by positivity
  calc 1 / (‖ρ‖ * ‖ρ + 1‖) ≤ 1 / ((3 / 4) * (1 + γ ^ 2)) := one_div_le_one_div_of_le hpos hprod
    _ = 4 / 3 * (1 / (1 + γ ^ 2)) := by field_simp

/-- [new, complete proof, unchecked] |Re L'/L(3/2, χ)| ≤ ∑ Λ(n) n^{-3/2}.
-L'/L = L(χΛ) on Re s > 1 (`DirichletCharacter.LSeries_twist_vonMangoldt_eq`), and
‖term (χΛ)‖ ≤ ‖term Λ‖ termwise (`LSeries.norm_term_le`, `DirichletCharacter.norm_le_one`). -/
theorem abs_re_logDeriv_LFunction_three_halves_le :
    |(logDeriv χ.LFunction (3 / 2 : ℂ)).re| ≤
      ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2) n‖ := by
  have hs : 1 < (3 / 2 : ℂ).re := by norm_num
  have hEq : χ.LFunction =ᶠ[nhds (3 / 2 : ℂ)] LSeries ↗χ := by
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show (3 / 2 : ℂ) ∈ re ⁻¹' Set.Ioi 1 from hs)] with z hz
    exact χ.LFunction_eq_LSeries hz
  have hL : logDeriv χ.LFunction (3 / 2 : ℂ) = -LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (3 / 2) := by
    rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
    ring
  have hsumΛ := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  have hle : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) (3 / 2) n‖ ≤
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2) n‖ := by
    intro n
    refine LSeries.norm_term_le _ ?_
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hsumχ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsumΛ
  rw [hL, neg_re, abs_neg]
  calc |(LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (3 / 2)).re|
      ≤ ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) (3 / 2)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' n, ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) (3 / 2) n‖ :=
        norm_tsum_le_tsum_norm hsumχ
    _ ≤ _ := Summable.tsum_le_tsum hle hsumχ hsumΛ

/-- Summability of Bach's sum (comparison with `m_ρ Re(1/(3/2 - ρ))`). -/
theorem summable_bach :
    Summable fun ρ : Zeros χ hχ => mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ := by
  have hg := summable_divisor_dirichletData_entireCompletion_mul_re_one_div_sub χ hχ (3 / 2)
  refine Summable.of_nonneg_of_le (fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (fun ρ => ?_) (hg.mul_left (4 / 3))
  have h := inv_norm_mul_le (zeros_re_eq_half χ hχ ρ.2)
  have hm : 0 ≤ mult χ hχ ρ := Nat.cast_nonneg _
  calc mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ = mult χ hχ ρ * (1 / ‖(ρ : ℂ) * (ρ + 1)‖) := by ring
    _ ≤ mult χ hχ ρ * ((4 / 3) * (1 / ((3 / 2 : ℂ) - ρ)).re) := mul_le_mul_of_nonneg_left h hm
    _ = (4 / 3) * (mult χ hχ ρ * (1 / ((3 / 2 : ℂ) - ρ)).re) := by ring

/-- [new, complete proof, unchecked] **Bach-type bound** for even primitive χ ≠ 1 mod N, under GRH:
  ∑_ρ m_ρ / ‖ρ(ρ+1)‖ ≤ (2/3) log N + 13/10.
STATEMENT CHANGE (v3): constant 13/10 instead of Lippmann–McGown's 10/9; it needs only
∑ Λ(n) n^{-3/2} ≤ 2 (`vonMangoldt_three_halves_le`), and the threshold sweep was redone with it.
Arithmetic: (4/3)(½ log N - 1/2 - 57/100 + 2) = (2/3) log N + 31/25 ≤ (2/3) log N + 13/10. -/
theorem bach_bound (hne : χ ≠ 1) (heven : χ.Even) :
    ∑' ρ : Zeros χ hχ, mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ ≤ (2 / 3) * Real.log N + 13 / 10 := by
  set g : Zeros χ hχ → ℝ := fun ρ => mult χ hχ ρ * (1 / ((3 / 2 : ℂ) - ρ)).re with hgdef
  have hg : Summable g :=
    summable_divisor_dirichletData_entireCompletion_mul_re_one_div_sub χ hχ (3 / 2)
  have hle : ∀ ρ : Zeros χ hχ, mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ ≤ (4 / 3) * g ρ := by
    intro ρ
    have h := inv_norm_mul_le (zeros_re_eq_half χ hχ ρ.2)
    have hm : 0 ≤ mult χ hχ ρ := Nat.cast_nonneg _
    calc mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ = mult χ hχ ρ * (1 / ‖(ρ : ℂ) * (ρ + 1)‖) := by ring
      _ ≤ mult χ hχ ρ * ((4 / 3) * (1 / ((3 / 2 : ℂ) - ρ)).re) :=
          mul_le_mul_of_nonneg_left h hm
      _ = (4 / 3) * g ρ := by simp only [hgdef]; ring
  have h1 := Summable.tsum_le_tsum hle (summable_bach χ hχ) (hg.mul_left (4 / 3))
  rw [tsum_mul_left] at h1
  have hL0 : L0 χ hχ (3 / 2) ≠ 0 :=
    dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ (by norm_num)
  have hsum : ∑' ρ, g ρ = (logDeriv (L0 χ hχ) (3 / 2)).re :=
    (re_logDeriv_dirichletData_entireCompletion_eq_tsum χ hχ hL0).symm
  have hL : χ.LFunction (3 / 2) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) (by norm_num)
  have hdig := logDeriv_dirichletData_entireCompletion_eq_digamma χ hχ hne hL
  rw [if_pos heven, show ((3 / 2 : ℂ) + 0) / 2 = 3 / 4 by norm_num] at hdig
  have hre : (logDeriv (L0 χ hχ) (3 / 2)).re = Real.log N / 2 +
      ((digamma (3 / 4 : ℂ)).re / 2 - Real.log Real.pi / 2) +
      (logDeriv χ.LFunction (3 / 2)).re := by
    rw [hdig]; simp [div_ofNat_re]
  have hψ := digamma_three_quarters_le
  have hπ := log_pi_ge
  have hLL : (logDeriv χ.LFunction (3 / 2 : ℂ)).re ≤ 2 :=
    (le_abs_self _).trans ((abs_re_logDeriv_LFunction_three_halves_le χ).trans
      vonMangoldt_three_halves_le)
  rw [hsum, hre] at h1
  nlinarith [h1, hψ, hπ, hLL]

-- `perron_fejer`, `perron_pole` are in `Perron.lean`; the interchange lemma, `gamma_term`,
-- `fejerSum_eq_integral`, `explicit_formula_fejer`, `fejer_lower_bound` and `lemmaA_input` are
-- in `Explicit.lean`; the numeric inputs are in `Numeric.lean`.

end Erdos1141

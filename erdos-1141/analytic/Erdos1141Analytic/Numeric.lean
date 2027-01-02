/-
Erdős #1141 — numerical inputs. Built against Mathlib 3b556f81 / TauCeti 234714a1.
No `sorry`.

  log_pi_ge          57/50 ≤ log π                    (Real.pi_gt_d2, Real.log_two_gt_d9)
  log_pi_le          log π ≤ 4/3                      (Real.pi_lt_d2, Real.quadratic_le_exp_of_nonneg)
  digamma_three_quarters_le   Re ψ(3/4) ≤ -1          (TauCeti Real.digamma_apply_add_nat, digamma_le_log_le)
  zeta_three_halves_ge        12/5 ≤ ∑ n^(-3/2)       (AntitoneOn.integral_le_sum, integral_rpow)
  log_sum_three_halves_le     ∑ log n · n^(-3/2) ≤ 23/5 (AntitoneOn.sum_le_integral, FTC)
  vonMangoldt_three_halves_le ∑ ‖term Λ (3/2) n‖ ≤ 2 (ArithmeticFunction.LSeries_vonMangoldt_eq, LSeries_deriv)
-/
import Mathlib
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

open Complex Real Set Filter MeasureTheory intervalIntegral LSeries
open scoped LSeries.notation

namespace Erdos1141

theorem log_pi_ge : (57 / 50 : ℝ) ≤ Real.log Real.pi := by
  have h1 : Real.log (157 / 50) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) (by have := Real.pi_gt_d2; norm_num at this ⊢; linarith)
  have h2 : Real.log ((2 : ℝ) ^ 33) ≤ Real.log ((157 / 50 : ℝ) ^ 20) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  have h3 := Real.log_two_gt_d9
  norm_num at h3
  linarith

theorem log_pi_le : Real.log Real.pi ≤ 4 / 3 := by
  rw [Real.log_le_iff_le_exp Real.pi_pos]
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 / 3 by norm_num)
  have hp := Real.pi_lt_d2
  norm_num at h hp ⊢
  linarith

theorem digamma_three_quarters_le : (Complex.digamma (3 / 4 : ℂ)).re ≤ -1 := by
  have hx : ∀ m : ℕ, (3 / 4 : ℝ) ≠ -(m : ℝ) := fun m h => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h34 : (Complex.digamma (3 / 4 : ℂ)).re = Real.digamma (3 / 4) := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.digamma_ofReal, ofReal_re]
  have hrec := Real.digamma_apply_add_nat hx 19
  have hlog := (Real.digamma_le_log_le (show (0 : ℝ) < 3 / 4 + ((19 : ℕ) : ℝ) by norm_num)).1
  have hS : (4 : ℝ) ≤ ∑ k ∈ Finset.range 19, ((3 / 4 : ℝ) + k)⁻¹ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hexp : Real.log ((3 / 4 : ℝ) + ((19 : ℕ) : ℝ)) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc (3 / 4 : ℝ) + ((19 : ℕ) : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
  rw [h34]
  linarith

/-! ### ζ(3/2) ≥ 12/5 -/

lemma summable_inv_rpow_three_halves : Summable fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
  Real.summable_nat_rpow_inv.mpr (by norm_num)

theorem zeta_three_halves_ge : (12 / 5 : ℝ) ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  set f : ℝ → ℝ := fun t => t ^ (-(3 / 2 : ℝ))
  have hanti : AntitoneOn f (Icc (2 : ℝ) (2 + (40000 : ℕ))) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by norm_num)
  have hint := hanti.integral_le_sum
  have hval : ∫ t in (2 : ℝ)..(2 + (40000 : ℕ)), f t =
      2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - (40002 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simp only [f]
    rw [integral_rpow (Or.inr ⟨by norm_num, by
      rw [Set.uIcc_of_le (by norm_num)]; intro h; linarith [h.1]⟩)]
    norm_num
    ring
  have hsq2 : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have ha : (1.4142 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [inv_eq_one_div (Real.sqrt 2), div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg 2),
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hb : (40002 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 200 := by
    calc (40002 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (40000 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 200 := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
            show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
  -- partial sum over n < 40002 dominates 1 + ∑_{i<40000} f(2+i)
  have hpart : 1 + ∑ i ∈ Finset.range 40000, f (2 + i) ≤
      ∑ n ∈ Finset.range (40000 + 2), ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f]
    have : ∀ i ∈ Finset.range 40000, (2 + (i : ℝ)) ^ (-(3 / 2 : ℝ)) =
        (((i + 1 + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun i _ => by
      rw [Real.rpow_neg (by positivity)]; push_cast; ring_nf
    rw [Finset.sum_congr rfl this]
    simp
    exact (add_comm _ _).le
  have htsum := summable_inv_rpow_three_halves.sum_le_tsum (Finset.range (40000 + 2))
    (fun n _ => by positivity)
  have hlow : (7 / 5 : ℝ) ≤ ∫ t in (2 : ℝ)..(2 + (40000 : ℕ)), f t := by
    rw [hval]; linarith
  have hsum := hlow.trans hint
  linarith

/-! ### ∑ log n · n^(-3/2) ≤ 23/5 -/

/-- `logTerm t = log t · t^(-3/2)`, antiderivative `logAntideriv t = -2 (log t + 2) t^(-1/2)`. -/
noncomputable def logTerm (t : ℝ) : ℝ := Real.log t * t ^ (-(3 / 2 : ℝ))
noncomputable def logAntideriv (t : ℝ) : ℝ := -2 * (Real.log t + 2) * t ^ (-(1 / 2 : ℝ))

lemma hasDerivAt_logAntideriv {t : ℝ} (ht : 0 < t) : HasDerivAt logAntideriv (logTerm t) t := by
  have h1 : HasDerivAt (fun u : ℝ => Real.log u + 2) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').add_const 2
  have h2 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h := (h1.mul h2).const_mul (-2 : ℝ)
  unfold logAntideriv logTerm
  convert h using 1
  · ext u; simp only [Pi.mul_apply]; ring
  · have e1 : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) := by norm_num
    have e2 : t⁻¹ * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; norm_num
    rw [e1]
    have : -2 * (t⁻¹ * t ^ (-(1 / 2 : ℝ)) + (Real.log t + 2) * (-(1 / 2) * t ^ (-(3 / 2 : ℝ)))) =
        Real.log t * t ^ (-(3 / 2 : ℝ)) := by rw [e2]; ring
    rw [← this]

lemma logTerm_antitone : AntitoneOn logTerm (Ici 2) := by
  have hconv : Convex ℝ (Ici (2 : ℝ)) := convex_Ici 2
  refine antitoneOn_of_deriv_nonpos hconv ?_ ?_ ?_
  · intro t ht
    have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
    exact ((Real.continuousAt_log ht0.ne').mul
      (Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne'))).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    exact ((Real.differentiableAt_log ht0.ne').mul
      (Real.differentiableAt_rpow_const_of_ne _ ht0.ne')).differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have hd : HasDerivAt logTerm (t⁻¹ * t ^ (-(3 / 2 : ℝ)) +
        Real.log t * ((-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ) - 1))) t :=
      (Real.hasDerivAt_log ht0.ne').mul (Real.hasDerivAt_rpow_const (Or.inl ht0.ne'))
    rw [hd.deriv]
    have hlog : (2 / 3 : ℝ) ≤ Real.log t := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (le_of_lt (mem_Ioi.mp ht))
      linarith
    have e : t ^ (-(3 / 2 : ℝ) - 1) = t⁻¹ * t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; ring_nf
    rw [e]
    have hp : 0 < t⁻¹ * t ^ (-(3 / 2 : ℝ)) := by positivity
    nlinarith

theorem log_sum_three_halves_le :
    ∑' n : ℕ, Real.log n * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 23 / 5 := by
  have hnn : ∀ n : ℕ, 0 ≤ Real.log n * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun n =>
    mul_nonneg (Real.log_natCast_nonneg n) (by positivity)
  refine Real.tsum_le_of_sum_range_le hnn fun K => ?_
  -- extend to range (K + 3) and split off n = 0, 1, 2
  have hmono : ∑ n ∈ Finset.range K, Real.log n * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
      ∑ n ∈ Finset.range (K + 3), Real.log n * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun n _ _ => hnn n
  refine hmono.trans ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range K, Real.log ((i + 1 + 1 + 1 : ℕ) : ℝ) *
      ((((i + 1 + 1 + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ ≤ -logAntideriv 2 := by
    have hanti : AntitoneOn logTerm (Icc (2 : ℝ) (2 + K)) := logTerm_antitone.mono (fun t ht => ht.1)
    have hs := hanti.sum_le_integral
    have hI : ∫ t in (2 : ℝ)..(2 + K), logTerm t = logAntideriv (2 + K) - logAntideriv 2 :=
      integral_eq_sub_of_hasDerivAt (fun t ht => hasDerivAt_logAntideriv (by
        rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.1]))
        ((logTerm_antitone.mono (show uIcc (2 : ℝ) (2 + K) ⊆ Ici 2 by
          rw [Set.uIcc_of_le (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])]
          exact fun t ht => ht.1)).intervalIntegrable)
    have hGneg : logAntideriv (2 + K) ≤ 0 := by
      unfold logAntideriv
      have : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)])
      have : 0 ≤ ((2 : ℝ) + K) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    have heq : ∀ i ∈ Finset.range K, logTerm (2 + ((i + 1 : ℕ) : ℝ)) =
        Real.log ((i + 1 + 1 + 1 : ℕ) : ℝ) * ((((i + 1 + 1 + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ :=
      fun i _ => by
        unfold logTerm
        rw [Real.rpow_neg (by positivity)]; push_cast; ring_nf
    rw [← Finset.sum_congr rfl heq]
    linarith [hs, hI, hGneg]
  have hG2 : -logAntideriv 2 ≤ 3.82 := by
    unfold logAntideriv
    have hl := Real.log_two_lt_d9
    have hsq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.7072 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity)
        (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    norm_num at hl ⊢
    nlinarith
  have hg2 : Real.log ((0 + 1 + 1 : ℕ) : ℝ) * ((((0 + 1 + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ ≤ 0.25 := by
    norm_num
    have hl := Real.log_two_lt_d9
    have hp : (2 : ℝ) ^ (3 / 2 : ℝ) ≥ 2.8 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      nlinarith [Real.le_sqrt_of_sq_le (show (1.4 : ℝ) ^ 2 ≤ 2 by norm_num)]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    norm_num at hl
    nlinarith
  simp only [Nat.cast_zero, Real.log_zero, zero_mul, Nat.cast_one, Real.log_one, zero_add] at hg2 ⊢
  push_cast at hg2 htail ⊢
  linarith

/-! ### ∑ Λ(n) n^(-3/2) ≤ 2 via L(Λ) = L(log)/L(1) -/

lemma term_norm_three_halves (f : ℕ → ℂ) (n : ℕ) :
    ‖LSeries.term f (3 / 2 : ℂ) n‖ = ‖f n‖ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
  · rw [if_neg hn]; norm_num; ring

/-- If every `f n` is a nonnegative real, the L-series at `3/2` has norm `∑ ‖term‖`. -/
lemma norm_LSeries_of_nonneg {f : ℕ → ℂ} (hf : ∀ n, f n = ((‖f n‖ : ℝ) : ℂ)) :
    ‖L f (3 / 2)‖ = ∑' n : ℕ, ‖LSeries.term f (3 / 2) n‖ := by
  have hreal : ∀ n : ℕ, LSeries.term f (3 / 2) n = ((‖LSeries.term f (3 / 2) n‖ : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [term_norm_three_halves, LSeries.term_of_ne_zero hn]
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [show ((n : ℂ)) ^ (3 / 2 : ℂ) = (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) by
        rw [ofReal_cpow hn0.le]; push_cast; rfl]
      conv_lhs => rw [hf n]
      push_cast; rw [div_eq_mul_inv]
  rw [LSeries, tsum_congr hreal, ← ofReal_tsum, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

theorem vonMangoldt_three_halves_le :
    ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2) n‖ ≤ 2 := by
  have hs : 1 < (3 / 2 : ℂ).re := by norm_num
  have habs : LSeries.abscissaOfAbsConv 1 < (3 / 2 : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs
  -- the three series have nonnegative real terms
  have hΛ : ‖L (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2)‖ =
      ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2) n‖ :=
    norm_LSeries_of_nonneg fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hlog : ‖L (LSeries.logMul 1) (3 / 2)‖ =
      ∑' n : ℕ, Real.log n * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [norm_LSeries_of_nonneg fun n => by
      simp only [LSeries.logMul, Pi.one_apply, mul_one, ← Complex.natCast_log]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]]
    congr 1; ext n
    rw [term_norm_three_halves]
    simp only [LSeries.logMul, Pi.one_apply, mul_one, ← Complex.natCast_log]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  have hone : ‖L 1 (3 / 2)‖ = ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [norm_LSeries_of_nonneg fun n => by simp]
    congr 1; ext n
    rw [term_norm_three_halves]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)]
    · simp
  have hEq : L (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (3 / 2) =
      L (LSeries.logMul 1) (3 / 2) / L 1 (3 / 2) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq hs, LSeries_deriv habs]; ring
  have hden : (12 / 5 : ℝ) ≤ ‖L 1 (3 / 2)‖ := hone ▸ zeta_three_halves_ge
  have hnum : ‖L (LSeries.logMul 1) (3 / 2)‖ ≤ 23 / 5 := hlog ▸ log_sum_three_halves_le
  rw [← hΛ, hEq, norm_div, div_le_iff₀ (by linarith)]
  linarith

end Erdos1141

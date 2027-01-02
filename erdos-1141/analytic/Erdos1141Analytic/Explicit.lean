/-
Erdős #1141 — interchange lemma, gamma term, Fejér explicit formula, and the final lower bound
that replaces Lippmann–McGown Prop. 1(2).

Built against Mathlib 3b556f81 / TauCeti 234714a1 and compiled on macOS 12 on 2027-01-01.
No `sorry` in this file. Numeric inputs come from `Numeric.lean`.
-/
import Erdos1141Analytic.Perron
import Erdos1141Analytic.Basic
import Erdos1141Analytic.Numeric
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Order

open MeasureTheory Set Complex Filter Topology TauCeti TauCeti.LFunctions
open scoped LSeries.notation

namespace Erdos1141

/-! ### The Perron kernel on `Re s = c` -/

/-- `K(t) = x^s / (s(s+1))`, `s = c + it`. -/
noncomputable def kern (x c t : ℝ) : ℂ :=
  (x : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))

lemma norm_cpow_vertical {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    ‖(x : ℂ) ^ ((c : ℂ) + t * I)‖ = x ^ c := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp

lemma vertical_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h; have := c_le_norm_vertical c t; rw [h, norm_zero] at this; linarith

lemma vertical_add_one_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I + 1 ≠ 0 := by
  intro h; have h2 := (c_le_norm_vertical c t).trans (norm_vertical_le_succ hc t)
  rw [h, norm_zero] at h2; linarith

lemma continuous_kern {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : Continuous (kern x c) := by
  unfold kern
  refine Continuous.div₀ ?_ (by fun_prop) fun t =>
    mul_ne_zero (vertical_ne_zero hc t) (vertical_add_one_ne_zero hc t)
  exact (continuous_const_cpow' (ofReal_ne_zero.mpr hx.ne')).comp (by fun_prop)

lemma norm_kern_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (t : ℝ) :
    ‖kern x c t‖ ≤ x ^ c * ((2 + 2 / c ^ 2) * (1 + t ^ 2)⁻¹) := by
  unfold kern
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_vertical hx]
  exact mul_le_mul_of_nonneg_left (norm_fejer_kernel_le hc t) (by positivity)

lemma integrable_kern {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : Integrable (kern x c) :=
  ((integrable_inv_one_add_sq.const_mul (2 + 2 / c ^ 2)).const_mul (x ^ c)).mono'
    (continuous_kern hx hc).aestronglyMeasurable
    (Eventually.of_forall fun t => norm_kern_le hx hc t)

lemma two_pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
  have := Real.pi_pos; exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)

/-- `∫ K = 2π (1 - 1/x)` for `x ≥ 1`. -/
lemma integral_kern {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) :
    ∫ t : ℝ, kern x c t = 2 * Real.pi * (1 - 1 / x) := by
  have h := perron_fejer x c (by linarith) hc
  rw [max_eq_right (by rw [sub_nonneg, div_le_one (by linarith)]; exact hx)] at h
  have : ∫ t : ℝ, kern x c t = 2 * Real.pi * ((1 / (2 * Real.pi)) * ∫ t : ℝ, kern x c t) := by
    field_simp
  rw [this]; unfold kern; rw [h]; push_cast; ring

/-- `∫ K/(s-a) = 2π (x^a/(a(a+1)) - 1/a + 1/(x(a+1)))`. -/
lemma integral_kern_pole {x c : ℝ} (hx : 1 < x) (a : ℂ) (hc : max 0 a.re < c) (ha0 : a ≠ 0)
    (ha1 : a ≠ -1) :
    ∫ t : ℝ, kern x c t / ((c : ℂ) + t * I - a) =
      2 * Real.pi * ((x : ℂ) ^ a / (a * (a + 1)) - 1 / a + 1 / (x * (a + 1))) := by
  have h := perron_pole x c hx a hc ha0 ha1
  have e : ∀ t : ℝ, kern x c t / ((c : ℂ) + t * I - a) = (x : ℂ) ^ ((c : ℂ) + t * I) /
      (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I - a)) := fun t => by
    unfold kern; rw [div_div]
  simp_rw [e]
  rw [← h, ← mul_assoc, mul_one_div_cancel two_pi_ne, one_mul]

lemma integrable_kern_pole {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (a : ℂ) (ha : a.re + 1 ≤ c) :
    Integrable fun t : ℝ => kern x c t / ((c : ℂ) + t * I - a) := by
  have hge : ∀ t : ℝ, 1 ≤ ‖(c : ℂ) + t * I - a‖ := fun t => by
    have := Complex.re_le_norm ((c : ℂ) + t * I - a); simp at this; linarith
  refine (integrable_kern hx hc).mono ?_ (Eventually.of_forall fun t => ?_)
  · refine ((continuous_kern hx hc).div₀ (by fun_prop) fun t => ?_).aestronglyMeasurable
    intro h; have := hge t; rw [h, norm_zero] at this; linarith
  · rw [norm_div]
    exact div_le_self (norm_nonneg _) (hge t)

/-! ### A real inequality for the domination -/

lemma inv_mul_le_rpow {A B R : ℝ} (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (hmax : R ≤ max A B) :
    1 / (A * B) ≤ R ^ (-(1 / 2 : ℝ)) * (A ^ (-(3 / 2 : ℝ)) + B ^ (-(3 / 2 : ℝ))) := by
  have split : ∀ {P Q : ℝ}, 0 < P → 0 < Q → Q ≤ P → R ≤ P →
      1 / (P * Q) ≤ R ^ (-(1 / 2 : ℝ)) * Q ^ (-(3 / 2 : ℝ)) := by
    intro P Q hP hQ hQP hRP
    have e1 : 1 / (P * Q) = P ^ (-(1 / 2 : ℝ)) * (P ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 : ℝ))) := by
      rw [← mul_assoc, ← Real.rpow_add hP, Real.rpow_neg_one, show -(1 / 2 : ℝ) + -(1 / 2) = -1
        by norm_num, Real.rpow_neg_one, one_div, mul_inv]
    have e2 : Q ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 : ℝ)) = Q ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hQ]; norm_num
    have h1 : P ^ (-(1 / 2 : ℝ)) ≤ Q ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hQ hQP (by norm_num)
    have h2 : P ^ (-(1 / 2 : ℝ)) ≤ R ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hR hRP (by norm_num)
    rw [e1]
    calc P ^ (-(1 / 2 : ℝ)) * (P ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 : ℝ)))
        ≤ R ^ (-(1 / 2 : ℝ)) * (Q ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 : ℝ))) := by
          apply mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
            (by positivity)
      _ = R ^ (-(1 / 2 : ℝ)) * Q ^ (-(3 / 2 : ℝ)) := by rw [e2]
  have hA' : 0 ≤ A ^ (-(3 / 2 : ℝ)) := by positivity
  have hB' : 0 ≤ B ^ (-(3 / 2 : ℝ)) := by positivity
  have hR' : 0 ≤ R ^ (-(1 / 2 : ℝ)) := by positivity
  rcases le_total B A with h | h
  · have := split hA hB h (by simpa [max_eq_left h] using hmax)
    nlinarith
  · have := split hB hA h (by simpa [max_eq_right h] using hmax)
    rw [mul_comm A B]; nlinarith

/-- `A^(-3/2) ≤ (1 + u²)^(-3/4)` when `A² ≥ 1 + u²`. -/
lemma rpow_neg_three_halves_le {A u : ℝ} (hA : 0 < A) (h : 1 + u ^ 2 ≤ A ^ 2) :
    A ^ (-(3 / 2 : ℝ)) ≤ ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  have e : A ^ (-(3 / 2 : ℝ)) = (A ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
  rw [e, Real.norm_eq_abs, sq_abs]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)

/-! ### Integrability of a tsum with summable integral norms -/

lemma integrable_tsum_of_summable {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ}
    (hF : ∀ i, Integrable (F i)) (hs : Summable fun i => ∫ t, ‖F i t‖)
    (hmeas : AEStronglyMeasurable (fun t => ∑' i, F i t))
    (hpt : ∀ t, Summable fun i => ‖F i t‖) : Integrable (fun t => ∑' i, F i t) := by
  refine ⟨hmeas, ?_⟩
  have key : ∀ t, ‖∑' i, F i t‖ₑ ≤ ∑' i, ‖F i t‖ₑ := fun t => by
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖∑' i, F i t‖ ≤ ENNReal.ofReal (∑' i, ‖F i t‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hpt t))
      _ = ∑' i, ENNReal.ofReal ‖F i t‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) (hpt t)
      _ = ∑' i, ‖F i t‖ₑ := by simp only [ofReal_norm]
  unfold HasFiniteIntegral
  calc ∫⁻ t, ‖∑' i, F i t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ := lintegral_mono key
    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum fun i => (hF i).1.enorm
    _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖) := by
        congr 1; ext i; rw [ofReal_integral_norm_eq_lintegral_eNorm (hF i)]
    _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun t => norm_nonneg _) hs]
        exact ENNReal.ofReal_lt_top

/-! ### The interchange lemma -/

section Interchange

variable (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h1 : OrderLE f 1) (hf0 : f 0 ≠ 0) (c : ℝ)
  (hzeros : ∀ ρ, f ρ = 0 → ρ.re + 1 ≤ c ∧ 2 * ρ.re ≤ c ∧ ρ ≠ -1)

set_option quotPrecheck false in
local notation "Supp" => (MeromorphicOn.divisor f Set.univ).support
set_option quotPrecheck false in
local notation "mm" ρ => (((MeromorphicOn.divisor f Set.univ ρ).toNat : ℕ) : ℂ)

include hf hf0 hzeros in
lemma zero_props (ρ : Supp) : f ρ = 0 ∧ (ρ : ℂ) ≠ 0 ∧ (ρ : ℂ).re + 1 ≤ c ∧ 2 * (ρ : ℂ).re ≤ c ∧
    (ρ : ℂ) ≠ -1 := by
  have h0 : f ρ = 0 := (hf.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero ρ.2
  refine ⟨h0, fun h => hf0 (h ▸ h0), (hzeros ρ h0).1, (hzeros ρ h0).2.1, (hzeros ρ h0).2.2⟩

include hzeros in
lemma f_ne_zero_vertical (hc : 0 < c) (t : ℝ) : f ((c : ℂ) + t * I) ≠ 0 := by
  intro h; have := (hzeros _ h).1; simp at this; linarith

/-- The `ρ`-term of the expanded integrand. -/
noncomputable def termF (x : ℝ) (ρ : Supp) (t : ℝ) : ℂ :=
  (mm ρ) * (1 / ((c : ℂ) + t * I - ρ) + 1 / ρ) * kern x c t

include hf hf0 hzeros in
lemma termF_eq (x : ℝ) (hx : 0 < x) (hc : 1 ≤ c) (ρ : Supp) (t : ℝ) :
    termF f c x ρ t = (mm ρ) * (kern x c t / ((c : ℂ) + t * I - ρ)) +
      (mm ρ) * (1 / ρ) * kern x c t := by
  unfold termF; ring

include hf hf0 hzeros in
/-- Pointwise domination of the `ρ`-term. -/
lemma norm_termF_le (x : ℝ) (hx : 0 < x) (hc : 1 ≤ c) (ρ : Supp) (t : ℝ) :
    ‖termF f c x ρ t‖ ≤ ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
      (Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
      (((1 : ℝ) + ‖t - (ρ : ℂ).im‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) +
        ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) := by
  obtain ⟨-, hρ0, hre1, hre2, -⟩ := zero_props f hf hf0 c hzeros ρ
  set s : ℂ := (c : ℂ) + t * I
  set β := (ρ : ℂ).re
  set γ := (ρ : ℂ).im
  have hc0 : 0 < c := by linarith
  have hs0 : s ≠ 0 := vertical_ne_zero hc0 t
  have hs1 : s + 1 ≠ 0 := vertical_add_one_ne_zero hc0 t
  have hρn : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
  -- squared norms
  have hA2 : ‖s - ρ‖ ^ 2 = (c - β) ^ 2 + (t - γ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s, β, γ]; ring
  have hB2 : ‖s + 1‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have hρ2 : ‖(ρ : ℂ)‖ ^ 2 = β ^ 2 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [β, γ]; ring
  have hsρ0 : s - ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s, β] at this; linarith
  have hA : 0 < ‖s - ρ‖ := norm_pos_iff.mpr hsρ0
  have hB : 0 < ‖s + 1‖ := norm_pos_iff.mpr hs1
  have hAu : 1 + (t - γ) ^ 2 ≤ ‖s - ρ‖ ^ 2 := by rw [hA2]; nlinarith
  have hBu : 1 + t ^ 2 ≤ ‖s + 1‖ ^ 2 := by rw [hB2]; nlinarith
  have hmax : ‖(ρ : ℂ)‖ / 2 ≤ max ‖s - ρ‖ ‖s + 1‖ := by
    have hsum : ‖(ρ : ℂ)‖ ^ 2 / 2 ≤ ‖s - ρ‖ ^ 2 + ‖s + 1‖ ^ 2 := by
      rw [hA2, hB2, hρ2]; nlinarith [sq_nonneg (t - γ / 2), sq_nonneg (c - β), mul_nonneg hc0.le
        (show (0:ℝ) ≤ c - 2 * β by linarith)]
    by_contra hlt; push_neg at hlt
    have h1' : ‖s - ρ‖ < ‖(ρ : ℂ)‖ / 2 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2' : ‖s + 1‖ < ‖(ρ : ℂ)‖ / 2 := lt_of_le_of_lt (le_max_right _ _) hlt
    nlinarith [norm_nonneg (s - ρ), norm_nonneg (s + 1)]
  -- algebraic identity: (1/(s-ρ) + 1/ρ) * (1/(s(s+1))) = 1/(ρ (s-ρ) (s+1))
  have hid : (1 / (s - ρ) + 1 / (ρ : ℂ)) * kern x c t =
      (x : ℂ) ^ s / ((ρ : ℂ) * (s - ρ) * (s + 1)) := by
    unfold kern
    show (1 / (s - ρ) + 1 / (ρ : ℂ)) * ((x : ℂ) ^ s / (s * (s + 1))) = _
    field_simp; ring
  have hnorm : ‖termF f c x ρ t‖ = ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
      (‖(ρ : ℂ)‖⁻¹ * (1 / (‖s - ρ‖ * ‖s + 1‖))) := by
    unfold termF
    rw [mul_assoc, hid, norm_mul, norm_div, norm_mul, norm_mul, norm_cpow_vertical hx]
    rw [Complex.norm_natCast]
    ring
  rw [hnorm]
  have hkey := inv_mul_le_rpow hA hB (by positivity) hmax
  have hA3 := rpow_neg_three_halves_le hA hAu
  have hB3 := rpow_neg_three_halves_le hB hBu
  have hconst : ‖(ρ : ℂ)‖⁻¹ * (‖(ρ : ℂ)‖ / 2) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) := by
    rw [Real.div_rpow hρn.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul, ← Real.sqrt_eq_rpow,
      show ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) = ‖(ρ : ℂ)‖ ^ (-(1 : ℝ)) * ‖(ρ : ℂ)‖ ^ (-(1 / 2 : ℝ)) by
        rw [← Real.rpow_add hρn]; norm_num,
      Real.rpow_neg_one]
    ring
  have hm : (0 : ℝ) ≤ ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) := Nat.cast_nonneg _
  have hxc : 0 ≤ x ^ c := by positivity
  calc ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
        (‖(ρ : ℂ)‖⁻¹ * (1 / (‖s - ρ‖ * ‖s + 1‖)))
      ≤ ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
        (‖(ρ : ℂ)‖⁻¹ * ((‖(ρ : ℂ)‖ / 2) ^ (-(1 / 2 : ℝ)) *
          (‖s - ρ‖ ^ (-(3 / 2 : ℝ)) + ‖s + 1‖ ^ (-(3 / 2 : ℝ))))) := by
        gcongr
    _ ≤ ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
        (‖(ρ : ℂ)‖⁻¹ * ((‖(ρ : ℂ)‖ / 2) ^ (-(1 / 2 : ℝ)) *
          (((1 : ℝ) + ‖t - γ‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) +
            ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)))) := by
        gcongr
    _ = _ := by rw [← mul_assoc (‖(ρ : ℂ)‖⁻¹), hconst]; ring

/-- `I₀ = ∫ (1+t²)^(-3/4)`. -/
noncomputable def I0 : ℝ := ∫ t : ℝ, ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)

lemma integrable_g : Integrable fun t : ℝ => ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
  integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)

lemma integrable_g_shift (γ : ℝ) :
    Integrable fun t : ℝ => ((1 : ℝ) + ‖t - γ‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
  integrable_g.comp_sub_right γ

include hf hf0 hzeros in
lemma integrable_termF (x : ℝ) (hx : 0 < x) (hc : 1 ≤ c) (ρ : Supp) :
    Integrable (termF f c x ρ) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨-, -, hre1, -, -⟩ := zero_props f hf hf0 c hzeros ρ
  have := ((integrable_kern_pole hx hc0 (ρ : ℂ) hre1).const_mul (mm ρ)).add
    ((integrable_kern hx hc0).const_mul ((mm ρ) * (1 / (ρ : ℂ))))
  refine this.congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]; rw [termF_eq f hf hf0 c hzeros x hx hc]

include hf hf0 hzeros h1 in
lemma countable_supp : Countable Supp := by
  have hsum := h1.summable_divisor_mul_norm_rpow hf (by norm_num : (1 : ℝ) < 3 / 2)
  rw [← countable_univ_iff]
  refine hsum.countable_support.mono fun ρ _ => ?_
  obtain ⟨-, hρ0, -⟩ := zero_props f hf hf0 c hzeros ρ
  exact mul_ne_zero (by exact_mod_cast ρ.2) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hρ0) _).ne'

/-- The last step of `summable_integral_norm_termF`, over plain reals (stated separately so that
no integral is unfolded while matching terms). -/
lemma zero_term_bound (n d X q J r : ℝ) (h : n ≤ |d|) (hX : 0 ≤ X) (hq : 0 ≤ q) (hJ : 0 ≤ J)
    (hr : 0 ≤ r) : n * X * (q * r) * (2 * J) ≤ X * q * (2 * J) * |d * r| := by
  rw [abs_mul, abs_of_nonneg hr]
  have hk : 0 ≤ X * q * (2 * J) * r :=
    mul_nonneg (mul_nonneg (mul_nonneg hX hq) (mul_nonneg zero_le_two hJ)) hr
  have := mul_le_mul_of_nonneg_left h hk
  linarith

include hf hf0 hzeros h1 in
lemma summable_integral_norm_termF (x : ℝ) (hx : 0 < x) (hc : 1 ≤ c) :
    Summable fun ρ : Supp => ∫ t, ‖termF f c x ρ t‖ := by
  have hsum := (h1.summable_divisor_mul_norm_rpow hf (by norm_num : (1 : ℝ) < 3 / 2)).abs
  have hS := hsum.mul_left (x ^ c * Real.sqrt 2 * (2 * I0))
  have A : ∀ ρ : Supp, ∫ t, ‖termF f c x ρ t‖ ≤ x ^ c * Real.sqrt 2 * (2 * I0) *
          |(MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))| := by
    intro ρ
    have hdom := (((integrable_g_shift (ρ : ℂ).im).add integrable_g).const_mul
      (((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
        (Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)))))
    have S1 : ∫ t, ‖termF f c x ρ t‖
      ≤ ∫ t, ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
          (Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
          (((1 : ℝ) + ‖t - (ρ : ℂ).im‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) +
            ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
        integral_mono (integrable_termF f hf hf0 c hzeros x hx hc ρ).norm hdom
          (fun t => norm_termF_le f hf hf0 c hzeros x hx hc ρ t)
    have S2 : (∫ t, ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
          (Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) *
          (((1 : ℝ) + ‖t - (ρ : ℂ).im‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) +
            ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2))) =
        ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * x ^ c *
          (Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) * (2 * I0) := by
      rw [integral_const_mul, integral_add (integrable_g_shift _) integrable_g,
        integral_sub_right_eq_self (fun t : ℝ => ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2))]
      unfold I0; ring
    have hI0 : 0 ≤ I0 := integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
    have htn : ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) ≤
        |(MeromorphicOn.divisor f Set.univ ρ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_natCast]
      exact Int.cast_le.mpr (by rw [Int.abs_eq_natAbs]; omega)
    exact (S1.trans_eq S2).trans (zero_term_bound _ _ _ _ _ _ htn (Real.rpow_nonneg hx.le c)
      (Real.sqrt_nonneg 2) hI0 (Real.rpow_nonneg (norm_nonneg _) _))
  exact Summable.of_nonneg_of_le (fun ρ => integral_nonneg fun t => norm_nonneg _) A hS

include hf h1 hf0 hzeros in
/-- **Interchange lemma** (complete proof). For `x > 1`, `c ≥ 1`:
`∫ logDeriv f (c+it) K(t) dt = 2π [ B(1-1/x) + ∑_ρ m_ρ (x^ρ - 1/x)/(ρ(ρ+1)) ]`, `B = logDeriv f 0`,
and the integrand is integrable. Mathlib: `integral_tsum_of_summable_integral_norm`,
`integral_add`, `integral_const_mul`; TauCeti: `OrderLE.logDeriv_eq_add_tsum`,
`OrderLE.summable_divisor_mul_norm_rpow`. -/
theorem perron_logDeriv_hadamard (x : ℝ) (hx : 1 < x) (hc : 1 ≤ c) :
    Integrable (fun t : ℝ => logDeriv f ((c : ℂ) + t * I) * kern x c t) ∧
    ∫ t : ℝ, logDeriv f ((c : ℂ) + t * I) * kern x c t =
      2 * Real.pi * (logDeriv f 0 * (1 - 1 / x) +
        ∑' ρ : Supp, (mm ρ) * (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))) := by
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by linarith
  haveI := countable_supp f hf h1 hf0 c hzeros
  have hexp : ∀ t : ℝ, logDeriv f ((c : ℂ) + t * I) * kern x c t =
      logDeriv f 0 * kern x c t + ∑' ρ : Supp, termF f c x ρ t := fun t => by
    rw [h1.logDeriv_eq_add_tsum hf hf0 (f_ne_zero_vertical f c hzeros hc0 t), add_mul,
      ← tsum_mul_right]
    rfl
  have hsumI := summable_integral_norm_termF f hf h1 hf0 c hzeros x hx0 hc
  have hint := integrable_termF f hf hf0 c hzeros x hx0 hc
  -- pointwise summability of norms (from the domination with a constant bound)
  have hpt : ∀ t, Summable fun ρ : Supp => ‖termF f c x ρ t‖ := fun t => by
    have hsum := (h1.summable_divisor_mul_norm_rpow hf (by norm_num : (1 : ℝ) < 3 / 2)).abs
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun ρ => (norm_termF_le f hf hf0 c hzeros x hx0 hc ρ t).trans ?_)
      (hsum.mul_left (x ^ c * Real.sqrt 2 * 2))
    have hg1 : ((1 : ℝ) + ‖t - (ρ : ℂ).im‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [norm_nonneg (t - (ρ : ℂ).im)])
        (by norm_num)
    have hg2 : ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [norm_nonneg t]) (by norm_num)
    have htn : ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) ≤
        |(MeromorphicOn.divisor f Set.univ ρ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_natCast]
      exact Int.cast_le.mpr (by rw [Int.abs_eq_natAbs]; omega)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)))]
    have h0 : 0 ≤ ((1 : ℝ) + ‖t - (ρ : ℂ).im‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by positivity
    have h0' : 0 ≤ ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by positivity
    have : 0 ≤ x ^ c * Real.sqrt 2 * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) := by positivity
    have hh := mul_le_mul htn (add_le_add hg1 hg2) (add_nonneg h0 h0') (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hh this]
  -- measurability of the tsum: it is the continuous function logDeriv f · K - B K
  have hcontLD : Continuous fun t : ℝ => logDeriv f ((c : ℂ) + t * I) := by
    have hd : Continuous (deriv f) := (hf.contDiff (n := 1)).continuous_deriv le_rfl
    simp only [logDeriv_apply]
    exact (hd.comp (by fun_prop)).div₀ (hf.continuous.comp (by fun_prop))
      (f_ne_zero_vertical f c hzeros hc0)
  have hmeas : AEStronglyMeasurable fun t => ∑' ρ : Supp, termF f c x ρ t := by
    refine (((hcontLD.mul (continuous_kern hx0 hc0)).sub
      ((continuous_const (y := logDeriv f 0)).mul (continuous_kern hx0 hc0))).aestronglyMeasurable).congr
      (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, hexp t]; ring
  have hintT := integrable_tsum_of_summable hint hsumI hmeas hpt
  have hintL : Integrable fun t : ℝ => logDeriv f ((c : ℂ) + t * I) * kern x c t := by
    have := ((integrable_kern hx0 hc0).const_mul (logDeriv f 0)).add hintT
    exact this.congr (Eventually.of_forall fun t => (hexp t).symm)
  refine ⟨hintL, ?_⟩
  simp_rw [hexp]
  rw [integral_add ((integrable_kern hx0 hc0).const_mul _) hintT, integral_const_mul,
    integral_kern hx.le hc0, ← integral_tsum_of_summable_integral_norm hint hsumI]
  have hterm : ∀ ρ : Supp, ∫ t, termF f c x ρ t =
      2 * Real.pi * ((mm ρ) * (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))) := by
    intro ρ
    obtain ⟨-, hρ0, hre1, -, hρm1⟩ := zero_props f hf hf0 c hzeros ρ
    simp_rw [termF_eq f hf hf0 c hzeros x hx0 hc ρ]
    rw [integral_add ((integrable_kern_pole hx0 hc0 _ hre1).const_mul _)
        ((integrable_kern hx0 hc0).const_mul _), integral_const_mul, integral_const_mul,
      integral_kern_pole hx (ρ : ℂ) (max_lt (by linarith) (by linarith)) hρ0 hρm1,
      integral_kern hx.le hc0]
    have hρ1 : (ρ : ℂ) + 1 ≠ 0 := fun h => hρm1 (eq_neg_of_add_eq_zero_left h)
    have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  push_cast
  ring

end Interchange

/-! ### Double pole: `∫ x^s/(s²(s+1)) = 2π (log x - 1 + 1/x)` -/

/-- `u - 1 - log u` on `(0,1]`, Mellin transform `1/(s²(s+1))`. -/
noncomputable def dblF (u : ℝ) : ℂ :=
  indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u -
    indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) u -
    (Real.log u : ℝ) • indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) u

lemma hasMellin_log_Ioc {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => (Real.log t : ℝ) • indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t) s
      (-(1 / s ^ 2)) := by
  have hloc : LocallyIntegrableOn (indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ))) (Ioi 0) :=
    ((locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ioc).locallyIntegrableOn _
  have htop : indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) =O[atTop] (· ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [indicator_of_notMem (fun h => by linarith [h.2])]; simp
  have hbot : indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, one_mul]
    by_cases h : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  obtain ⟨hconv, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot (by simpa)
  refine ⟨hconv, ?_⟩
  -- mellin of the indicator is 1/z near s
  have hev : mellin (indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ))) =ᶠ[𝓝 s] fun z => 1 / z := by
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show s ∈ re ⁻¹' Ioi 0 from hs)] with z hz
    exact (hasMellin_one_Ioc hz).2
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hd2 : HasDerivAt (fun z : ℂ => 1 / z) (-(1 / s ^ 2)) s := by
    simpa [one_div] using hasDerivAt_inv hs0
  exact hder.unique (hd2.congr_of_eventuallyEq hev)

lemma hasMellin_dblF {s : ℂ} (hs : 0 < s.re) : HasMellin dblF s (1 / (s ^ 2 * (s + 1))) := by
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h0 := hasMellin_cpow_Ioc (0 : ℂ) (s := s) (by simpa using hs)
  have hl := hasMellin_log_Ioc hs
  have hd := hasMellin_sub (hasMellin_sub h1.1 h0.1).1 hl.1
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  refine ⟨hd.1, ?_⟩
  rw [show dblF = fun t => (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t -
      indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) t) -
      (Real.log t : ℝ) • indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t from rfl,
    hd.2, (hasMellin_sub h1.1 h0.1).2, h1.2, h0.2, hl.2]
  have e2 : s ^ 2 * s⁻¹ = s := by field_simp
  have e3 : s ^ 3 * s⁻¹ = s ^ 2 := by field_simp
  field_simp; ring_nf; rw [e2, e3]; ring

lemma dblF_eq_near {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    dblF =ᶠ[𝓝 x] fun u : ℝ => (u : ℂ) - 1 - (Real.log u : ℂ) := by
  filter_upwards [Ioo_mem_nhds hx0 hx1] with u hu
  have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  simp only [dblF, indicator_of_mem hm, cpow_one, cpow_zero, real_smul, mul_one]

/-- (complete proof) For `x > 1`, `c > 0`:
`(1/2π) ∫ x^s/(s²(s+1)) dt = log x - 1 + 1/x`. -/
theorem perron_double (x c : ℝ) (hx : 1 < x) (hc : 0 < c) :
    ∫ t : ℝ, kern x c t / ((c : ℂ) + t * I) =
      2 * Real.pi * ((Real.log x : ℂ) - 1 + 1 / x) := by
  have hx0 : 0 < x := by linarith
  have hcre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t => by simp
  have hM : ∀ t : ℝ, mellin dblF ((c : ℂ) + t * I) =
      1 / (((c : ℂ) + t * I) ^ 2 * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_dblF (by rw [hcre]; exact hc)).2
  have hconv : MellinConvergent dblF c := (hasMellin_dblF (by simpa using hc)).1
  have hVI : VerticalIntegrable (mellin dblF) c := by
    unfold VerticalIntegrable
    simp_rw [hM]
    refine (verticalIntegrable_fejer hc).norm.const_mul (1 / c) |>.mono'
      ?_ (Eventually.of_forall fun t => ?_)
    · exact (continuous_const.div₀ (by fun_prop) fun t =>
        mul_ne_zero (pow_ne_zero 2 (vertical_ne_zero hc t))
          (vertical_add_one_ne_zero hc t)).aestronglyMeasurable
    · have hcn := c_le_norm_vertical c t
      rw [norm_div, norm_one, norm_mul, norm_pow, norm_div, norm_one, norm_mul]
      have hp1 : 0 < ‖(c : ℂ) + t * I‖ := lt_of_lt_of_le hc hcn
      have hp2 : 0 < ‖(c : ℂ) + t * I + 1‖ := norm_pos_iff.mpr (vertical_add_one_ne_zero hc t)
      rw [div_le_iff₀ (by positivity), sq]
      field_simp
      exact hcn
  have hxy0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have hxy1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hcont : ContinuousAt dblF x⁻¹ := by
    refine ContinuousAt.congr ?_ (dblF_eq_near hxy0 hxy1).symm
    have := (Real.continuousAt_log hxy0.ne')
    fun_prop
  have key := mellinInv_mellin_eq c dblF hxy0 hconv hVI hcont
  rw [mellinInv] at key
  simp_rw [hM, inv_ofReal_cpow_neg hx0, smul_eq_mul, mul_one_div] at key
  rw [(dblF_eq_near hxy0 hxy1).eq_of_nhds, Complex.real_smul, Real.log_inv] at key
  have e : ∀ t : ℝ, kern x c t / ((c : ℂ) + t * I) = (x : ℂ) ^ ((c : ℂ) + t * I) /
      (((c : ℂ) + t * I) ^ 2 * ((c : ℂ) + t * I + 1)) := fun t => by
    unfold kern; rw [div_div]; congr 1; ring
  simp_rw [e]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := two_pi_ne
  have := congrArg (fun z => (2 * Real.pi : ℂ) * z) key
  rw [← mul_assoc] at this
  push_cast at this ⊢
  rw [show (2 * (Real.pi : ℂ)) * (1 / (2 * Real.pi)) = 1 by field_simp, one_mul] at this
  rw [this]; push_cast; ring

/-! ### The gamma term, via Hadamard for `1/Γ(s/2+1)` -/

/-- `h(s) = 1/Γ(s/2 + 1)`. -/
noncomputable def hG (s : ℂ) : ℂ := (Complex.Gamma ((1 / 2 : ℂ) * s + 1))⁻¹

lemma hG_differentiable : Differentiable ℂ hG := by
  have h := Complex.differentiable_one_div_Gamma.comp
    (show Differentiable ℂ (fun s : ℂ => (1 / 2 : ℂ) * s + 1) by fun_prop)
  exact h

lemma hG_orderLE : OrderLE hG 1 := orderLE_inv_Gamma.comp_mul_add (1 / 2) 1

lemma hG_zero : hG 0 ≠ 0 := by simp [hG, Complex.Gamma_one]

lemma hG_zeros (ρ : ℂ) (h : hG ρ = 0) :
    ∃ m : ℕ, ρ = -(2 * (m : ℂ) + 2) := by
  have hΓ : Complex.Gamma ((1 / 2 : ℂ) * ρ + 1) = 0 := by simpa [hG] using h
  obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp hΓ
  exact ⟨m, by linear_combination 2 * hm⟩

lemma hG_zero_props (ρ : ℂ) (h : hG ρ = 0) : ρ.re + 1 ≤ 2 ∧ 2 * ρ.re ≤ 2 ∧ ρ ≠ -1 := by
  obtain ⟨m, rfl⟩ := hG_zeros ρ h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by simp; linarith, by simp; linarith, fun h' => ?_⟩
  have := congrArg Complex.re h'; simp at this; linarith

lemma logDeriv_hG {s : ℂ} (hs : ∀ m : ℕ, (1 / 2 : ℂ) * s + 1 ≠ -(m : ℂ)) :
    logDeriv hG s = -(1 / 2) * digamma ((1 / 2 : ℂ) * s + 1) := by
  have hΓ : Complex.Gamma ((1 / 2 : ℂ) * s + 1) ≠ 0 := Complex.Gamma_ne_zero hs
  have hd : HasDerivAt (fun z => Complex.Gamma ((1 / 2 : ℂ) * z + 1))
      ((1 / 2) * deriv Complex.Gamma ((1 / 2 : ℂ) * s + 1)) s := by
    have := (Complex.differentiableAt_Gamma _ hs).hasDerivAt.comp s
      (((hasDerivAt_id s).const_mul (1 / 2 : ℂ)).add_const 1)
    exact this.congr_deriv (by ring)
  have hdi : deriv hG s = -((1 / 2) * deriv Complex.Gamma ((1 / 2 : ℂ) * s + 1)) /
      Complex.Gamma ((1 / 2 : ℂ) * s + 1) ^ 2 := (hd.inv hΓ).deriv
  rw [logDeriv_apply, hdi, digamma_def, logDeriv_apply]
  unfold hG
  field_simp

/-- `logDeriv hG 0 = γ/2`. -/
lemma logDeriv_hG_zero : logDeriv hG 0 = (Real.eulerMascheroniConstant : ℂ) / 2 := by
  rw [logDeriv_hG (by intro m h; have := congrArg Complex.re h; simp at this; linarith)]
  simp [digamma_one]; ring

/-- `½ψ(s/2) = -logDeriv hG s - 1/s` on `Re s > 0`. -/
lemma half_digamma_half_eq {s : ℂ} (hs : 0 < s.re) :
    (1 / 2) * digamma (s / 2) = -logDeriv hG s - 1 / s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hnp : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hnp1 : ∀ m : ℕ, (1 / 2 : ℂ) * s + 1 ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  rw [logDeriv_hG hnp1, show (1 / 2 : ℂ) * s + 1 = s / 2 + 1 by ring,
    digamma_apply_add_one (s / 2) hnp]
  field_simp; ring

/-- **gamma_term** (complete proof). STATEMENT CHANGE from v2: the zero sum of
`1/Γ(s/2+1)` is left as a tsum over its divisor support (each of its terms has real part ≤ 0,
see `re_gamma_zero_term_nonpos`), so no multiplicities need computing. For `x > 1`:
`∫ ½ψ(s/2) K dt = 2π [ -(γ/2)(1-1/x) - ∑_ρ m_ρ (x^ρ - 1/x)/(ρ(ρ+1)) - (log x - 1 + 1/x) ]`. -/
theorem gamma_term (x : ℝ) (hx : 1 < x) :
    Integrable (fun t : ℝ => (1 / 2) * digamma (((2 : ℂ) + t * I) / 2) * kern x 2 t) ∧
    ∫ t : ℝ, (1 / 2) * digamma (((2 : ℂ) + t * I) / 2) * kern x 2 t =
      2 * Real.pi * (-((Real.eulerMascheroniConstant : ℂ) / 2) * (1 - 1 / x) -
        ∑' ρ : (MeromorphicOn.divisor hG Set.univ).support,
          (((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℕ) : ℂ) *
            (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1))) -
        ((Real.log x : ℂ) - 1 + 1 / x)) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hI, hV⟩ := perron_logDeriv_hadamard hG hG_differentiable hG_orderLE hG_zero 2
    hG_zero_props x hx (by norm_num)
  simp only [Complex.ofReal_ofNat] at hI hV
  have hpt : ∀ t : ℝ, (1 / 2) * digamma (((2 : ℂ) + t * I) / 2) * kern x 2 t =
      -(logDeriv hG ((2 : ℂ) + t * I) * kern x 2 t) - kern x 2 t / ((2 : ℂ) + t * I) := by
    intro t
    rw [half_digamma_half_eq (by simp)]
    ring
  have hD : Integrable fun t : ℝ => kern x 2 t / ((2 : ℂ) + t * I) := by
    have := integrable_kern_pole hx0 (by norm_num : (0 : ℝ) < 2) 0 (by simp)
    simpa using this
  have hint : Integrable fun t : ℝ => (1 / 2) * digamma (((2 : ℂ) + t * I) / 2) * kern x 2 t :=
    (hI.neg.sub hD).congr (Eventually.of_forall fun t => (hpt t).symm)
  refine ⟨hint, ?_⟩
  simp_rw [hpt]
  have hI' : Integrable fun t : ℝ => -(logDeriv hG ((2 : ℂ) + t * I) * kern x 2 t) := hI.neg
  have hPD := perron_double x 2 hx (by norm_num)
  simp only [Complex.ofReal_ofNat] at hPD
  rw [integral_sub hI' hD, integral_neg, hV, hPD, logDeriv_hG_zero]
  push_cast
  ring

/-- Each zero term of `hG` has nonpositive real part: `ρ = -(2m+2)` is real, `ρ(ρ+1) > 0`,
`x^ρ ≤ x^(-1) = 1/x` for `x ≥ 1`. -/
lemma re_gamma_zero_term_nonpos (x : ℝ) (hx : 1 ≤ x)
    (ρ : (MeromorphicOn.divisor hG Set.univ).support) :
    ((((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℕ) : ℂ) *
      (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))).re ≤ 0 := by
  have h0 : hG ρ = 0 := (hG_differentiable.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero ρ.2
  obtain ⟨m, hm⟩ := hG_zeros ρ h0
  have hx0 : 0 < x := by linarith
  set r : ℝ := -(2 * (m : ℝ) + 2) with hr
  have hρr : (ρ : ℂ) = (r : ℂ) := by rw [hm, hr]; push_cast; ring
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hrle : r ≤ -1 := by rw [hr]; linarith
  have hpow : (x : ℂ) ^ (ρ : ℂ) = ((x ^ r : ℝ) : ℂ) := by
    rw [hρr, ← ofReal_cpow hx0.le]
  have hxr : x ^ r ≤ 1 / x := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx hrle
  have hden : 0 < r * (r + 1) := by nlinarith
  rw [hpow, show (ρ : ℂ) * (ρ + 1) = (r : ℂ) * (r + 1) by rw [hρr]]
  have : ((((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℕ) : ℂ) *
      ((((x ^ r : ℝ) : ℂ) - 1 / x) / ((r : ℂ) * (r + 1)))) =
      ((((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℝ) * ((x ^ r - 1 / x) / (r * (r + 1))) :
        ℝ) : ℂ) := by push_cast; ring
  rw [this, ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

/-- Summability of the zero sum of `hG` (its zeros are `-(2m+2)`, so each term is
`≤ 4 m_ρ ‖ρ‖⁻²` in norm). -/
lemma gamma_zero_sum_summable (x : ℝ) (hx : 1 < x) :
    Summable fun ρ : (MeromorphicOn.divisor hG Set.univ).support =>
      (((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℕ) : ℂ) *
        (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1))) := by
  have hx0 : 0 < x := by linarith
  have hsum := (hG_orderLE.summable_divisor_mul_norm_rpow hG_differentiable
    (by norm_num : (1 : ℝ) < 2)).abs
  refine Summable.of_norm_bounded (hsum.mul_left 4) fun ρ => ?_
  have h0 : hG ρ = 0 := (hG_differentiable.analyticAt ρ).apply_eq_zero_of_divisor_ne_zero ρ.2
  obtain ⟨m, hm⟩ := hG_zeros ρ h0
  set r : ℝ := -(2 * (m : ℝ) + 2) with hr
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hρr : (ρ : ℂ) = (r : ℂ) := by rw [hm, hr]; push_cast; ring
  have hrle : r ≤ -2 := by rw [hr]; linarith
  have hnρ : ‖(ρ : ℂ)‖ = -r := by rw [hρr, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  have hpow : ‖(x : ℂ) ^ (ρ : ℂ)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos hx0, hρr, ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
  have hnum : ‖(x : ℂ) ^ (ρ : ℂ) - 1 / x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx.le
    linarith
  have hden : ‖(ρ : ℂ)‖ ^ 2 / 2 ≤ ‖(ρ : ℂ) * (ρ + 1)‖ := by
    rw [norm_mul, hρr, show (r : ℂ) + 1 = ((r + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_neg (by linarith), abs_of_neg (by linarith)]
    nlinarith
  have htn : ((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℝ) ≤
      |(MeromorphicOn.divisor hG Set.univ ρ : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_natCast]
    exact Int.cast_le.mpr (by rw [Int.abs_eq_natAbs]; omega)
  have hρpos : 0 < ‖(ρ : ℂ)‖ := by rw [hnρ]; linarith
  rw [norm_mul, norm_div, Complex.norm_natCast, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖(ρ : ℂ)‖ ^ (-(2 : ℝ))),
    Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  have hq : ‖(x : ℂ) ^ (ρ : ℂ) - 1 / x‖ / ‖(ρ : ℂ) * (ρ + 1)‖ ≤ 4 * (‖(ρ : ℂ)‖ ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by nlinarith), ← div_eq_mul_inv]
    calc ‖(x : ℂ) ^ (ρ : ℂ) - 1 / x‖ ≤ 2 := hnum
      _ = 4 / ‖(ρ : ℂ)‖ ^ 2 * (‖(ρ : ℂ)‖ ^ 2 / 2) := by field_simp; ring
      _ ≤ 4 / ‖(ρ : ℂ)‖ ^ 2 * ‖(ρ : ℂ) * (ρ + 1)‖ :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  calc ((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℝ) *
        (‖(x : ℂ) ^ (ρ : ℂ) - 1 / x‖ / ‖(ρ : ℂ) * (ρ + 1)‖)
      ≤ |(MeromorphicOn.divisor hG Set.univ ρ : ℝ)| * (4 * (‖(ρ : ℂ)‖ ^ 2)⁻¹) :=
        mul_le_mul htn hq (by positivity) (abs_nonneg _)
    _ = 4 * (|(MeromorphicOn.divisor hG Set.univ ρ : ℝ)| * (‖(ρ : ℂ)‖ ^ 2)⁻¹) := by ring

/-! ### Fejér sum as a Perron integral -/

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)

/-- (complete proof) `2π ∑_{n≤x} Λ(n)χ(n)(1 - n/x) = ∫ (-L'/L)(2+it) K(t) dt`,
and the integrand is integrable. Mathlib: `DirichletCharacter.LSeries_twist_vonMangoldt_eq`,
`LSeries`, `integral_tsum_of_summable_integral_norm`, `LSeriesSummable_vonMangoldt`. -/
theorem fejerSum_eq_integral (x : ℝ) (hx : 1 ≤ x) :
    Integrable (fun t : ℝ => -logDeriv χ.LFunction ((2 : ℂ) + t * I) * kern x 2 t) ∧
    ∫ t : ℝ, -logDeriv χ.LFunction ((2 : ℂ) + t * I) * kern x 2 t =
      2 * Real.pi * ∑ n ∈ Finset.Iic ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * (1 - n / x) := by
  have hx0 : 0 < x := by linarith
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  -- -L'/L(s) = ∑ a n / n^s on Re s = 2
  have hL : ∀ t : ℝ, -logDeriv χ.LFunction ((2 : ℂ) + t * I) =
      ∑' n : ℕ, LSeries.term a ((2 : ℂ) + t * I) n := by
    intro t
    have hre : 1 < ((2 : ℂ) + t * I).re := by simp
    have hEq : χ.LFunction =ᶠ[𝓝 ((2 : ℂ) + t * I)] LSeries ↗χ := by
      filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show (2 : ℂ) + t * I ∈ re ⁻¹' Ioi 1 from hre)] with z hz
      exact χ.LFunction_eq_LSeries hz
    rw [logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds, neg_div',
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre, LSeries]
    congr 1; ext n; simp only [a, LSeries.term, Pi.mul_apply]; ring_nf
  have hterm : ∀ (n : ℕ) (t : ℝ), LSeries.term a ((2 : ℂ) + t * I) n * kern x 2 t =
      if n = 0 then 0 else a n * kern (x / n) 2 t := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [if_neg hn, LSeries.term_of_ne_zero hn]
      unfold kern
      have hdiv : ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) =
          (x : ℂ) ^ ((2 : ℂ) + t * I) / (n : ℂ) ^ ((2 : ℂ) + t * I) := by
        rw [ofReal_div, div_eq_mul_inv, ← ofReal_inv, Complex.mul_cpow_ofReal_nonneg hx0.le
            (inv_nonneg.mpr hn0.le), ofReal_inv,
          inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hn0.le]; exact Real.pi_ne_zero.symm),
          ofReal_natCast, div_eq_mul_inv]
      push_cast at hdiv ⊢
      rw [hdiv]; ring
  set F : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * kern (x / n) 2 t
  have hFint : ∀ n, Integrable (F n) := fun n => by
    by_cases hn : n = 0
    · simp [F, hn]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [F, hn, if_false]
      exact (integrable_kern (div_pos hx0 hn0) (by norm_num)).const_mul _
  have hFnorm : ∀ n, ∫ t, ‖F n t‖ ≤ ‖a n‖ / (n : ℝ) ^ 2 *
      (x ^ (2 : ℝ) * ((2 + 2 / 2 ^ 2) * Real.pi)) := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [F, hn, if_false, norm_mul]
      rw [integral_const_mul]
      have hb : ∫ t, ‖kern (x / n) 2 t‖ ≤ (x / n) ^ (2 : ℝ) * ((2 + 2 / 2 ^ 2) * Real.pi) := by
        calc ∫ t, ‖kern (x / n) 2 t‖ ≤ ∫ t, (x / n) ^ (2 : ℝ) * ((2 + 2 / 2 ^ 2) * (1 + t ^ 2)⁻¹) :=
              integral_mono (integrable_kern (div_pos hx0 hn0) (by norm_num)).norm
                ((integrable_inv_one_add_sq.const_mul _).const_mul _)
                (fun t => norm_kern_le (div_pos hx0 hn0) (by norm_num) t)
          _ = (x / n) ^ (2 : ℝ) * ((2 + 2 / 2 ^ 2) * Real.pi) := by
              rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
      rw [Real.div_rpow hx0.le hn0.le, Real.rpow_two (n : ℝ)] at hb
      calc ‖a n‖ * ∫ t, ‖kern (x / n) 2 t‖
          ≤ ‖a n‖ * (x ^ (2 : ℝ) / (n : ℝ) ^ 2 * ((2 + 2 / 2 ^ 2) * Real.pi)) :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = _ := by ring
  have hsumA : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ 2 := by
    have := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) this
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos
        (Nat.pos_of_ne_zero hn)]
      simp only [a, norm_mul, re_ofNat]
      gcongr
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · rw [Real.rpow_two]
  have hsumF : Summable fun n => ∫ t, ‖F n t‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hFnorm
      (hsumA.mul_right _)
  have hcont : Continuous fun t : ℝ => -logDeriv χ.LFunction ((2 : ℂ) + t * I) * kern x 2 t := by
    have hdiff : ∀ t : ℝ, DifferentiableAt ℂ χ.LFunction ((2 : ℂ) + t * I) := fun t =>
      χ.differentiableAt_LFunction ((2 : ℂ) + t * I)
        (Or.inl (by intro h; have := congrArg Complex.re h; norm_num at this))
    have hne : ∀ t : ℝ, χ.LFunction ((2 : ℂ) + t * I) ≠ 0 := fun t =>
      χ.LFunction_ne_zero_of_one_le_re (Or.inr (show (2 : ℂ) + t * I ≠ 1 by
        intro h; have := congrArg Complex.re h; norm_num at this)) (by simp)
    have hLan : DifferentiableOn ℂ χ.LFunction {z | 1 < z.re} := fun z hz =>
      (χ.differentiableAt_LFunction z (Or.inl (by intro h; rw [h] at hz; simp at hz))
        ).differentiableWithinAt
    have hderc : ContinuousOn (deriv χ.LFunction) {z | 1 < z.re} :=
      (hLan.deriv (isOpen_lt continuous_const continuous_re)).continuousOn
    have hline : Continuous fun t : ℝ => (2 : ℂ) + t * I := by fun_prop
    have hmaps : ∀ t : ℝ, (2 : ℂ) + t * I ∈ {z : ℂ | 1 < z.re} := fun t => by simp
    simp only [logDeriv_apply]
    refine ((hderc.comp_continuous hline hmaps).div₀ ?_ hne).neg.mul (continuous_kern hx0
      (by norm_num))
    exact hLan.continuousOn.comp_continuous hline hmaps
  have hpw : ∀ t : ℝ, -logDeriv χ.LFunction ((2 : ℂ) + t * I) * kern x 2 t = ∑' n, F n t := by
    intro t; rw [hL t, ← tsum_mul_right]; congr 1; ext n; exact hterm n t
  have hpt : ∀ t, Summable fun n => ‖F n t‖ := fun t => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hsumA.mul_right (x ^ (2 : ℝ) * (2 + 2 / 2 ^ 2)))
    by_cases hn : n = 0
    · simp [F, hn]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [F, hn, if_false, norm_mul]
      have hk := norm_kern_le (div_pos hx0 hn0) (by norm_num : (0 : ℝ) < 2) t
      rw [Real.div_rpow hx0.le hn0.le, Real.rpow_two (n : ℝ)] at hk
      have hinv : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      calc ‖a n‖ * ‖kern (x / n) 2 t‖
          ≤ ‖a n‖ * (x ^ (2 : ℝ) / (n : ℝ) ^ 2 * ((2 + 2 / 2 ^ 2) * (1 + t ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        _ ≤ ‖a n‖ * (x ^ (2 : ℝ) / (n : ℝ) ^ 2 * ((2 + 2 / 2 ^ 2) * 1)) := by gcongr
        _ = ‖a n‖ / (n : ℝ) ^ 2 * (x ^ (2 : ℝ) * (2 + 2 / 2 ^ 2)) := by ring
  have hint : Integrable fun t : ℝ => -logDeriv χ.LFunction ((2 : ℂ) + t * I) * kern x 2 t :=
    (integrable_tsum_of_summable hFint hsumF
      ((hcont.aestronglyMeasurable).congr (Eventually.of_forall hpw)) hpt).congr
      (Eventually.of_forall fun t => (hpw t).symm)
  refine ⟨hint, ?_⟩
  simp_rw [hpw]
  rw [← integral_tsum_of_summable_integral_norm hFint hsumF]
  have hval : ∀ n, ∫ t, F n t = 2 * Real.pi *
      (if n ≤ ⌊x⌋₊ then a n * (1 - n / x) else 0) := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn, a]
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [F, hn, if_false]
      rw [integral_const_mul]
      have hp := perron_fejer (x / n) 2 (div_pos hx0 hn0) (by norm_num)
      have hI : ∫ t, kern (x / n) 2 t = 2 * Real.pi * ((max 0 (1 - 1 / (x / n)) : ℝ) : ℂ) := by
        unfold kern; rw [← hp, ← mul_assoc, mul_one_div_cancel two_pi_ne, one_mul]
      rw [hI]
      by_cases hle : n ≤ ⌊x⌋₊
      · have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hle
        rw [if_pos hle, max_eq_right (by rw [one_div_div, sub_nonneg, div_le_one hx0]; exact hnx),
          one_div_div]
        push_cast; ring
      · have hnx : x < n := by
          by_contra h; push_neg at h; exact hle (Nat.le_floor h)
        rw [if_neg hle, max_eq_left (by rw [one_div_div, sub_nonpos, le_div_iff₀ hx0]; linarith)]
        simp
  simp_rw [hval]
  rw [tsum_mul_left, tsum_eq_sum (s := Finset.Iic ⌊x⌋₊)]
  · rw [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Iic.mp hn)]
  · intro n hn; rw [if_neg (fun h => hn (Finset.mem_Iic.mpr h))]

/-! ### Explicit formula and the final bound -/

/-- (complete proof) **Explicit formula, Fejér weight**, χ even primitive, χ ≠ 1,
x > 1:
`2π ∑_{n≤x} Λ(n)χ(n)(1-n/x) = 2π [ -B(1-1/x) - ∑_ρ m_ρ (x^ρ-1/x)/(ρ(ρ+1))
   + ½ log(N/π)(1-1/x) + G(x) ]` where `G(x)` is the right side of `gamma_term` / 2π. -/
theorem explicit_formula_fejer (hne : χ ≠ 1) (heven : χ.Even) (x : ℝ) (hx : 1 < x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * (1 - n / x) =
      -logDeriv (L0 χ hχ) 0 * (1 - 1 / x) -
        ∑' ρ : Zeros χ hχ, (mult χ hχ ρ : ℂ) *
          (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1))) +
        ((Real.log N - Real.log Real.pi) / 2 : ℝ) * (1 - 1 / x) +
        (-((Real.eulerMascheroniConstant : ℂ) / 2) * (1 - 1 / x) -
          ∑' ρ : (MeromorphicOn.divisor hG Set.univ).support,
            (((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℕ) : ℂ) *
              (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1))) -
          ((Real.log x : ℂ) - 1 + 1 / x)) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨hIF, hF⟩ := fejerSum_eq_integral χ x hx.le
  -- L0 data
  have hL0d := (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
  have hL0o := dirichletData_entireCompletion_orderLE_one χ hχ
  have hL00 : L0 χ hχ 0 ≠ 0 := by
    intro h
    have := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ h
    simp at this
  have hL0z : ∀ ρ, L0 χ hχ ρ = 0 → ρ.re + 1 ≤ 2 ∧ 2 * ρ.re ≤ 2 ∧ ρ ≠ -1 := by
    intro ρ h
    have := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ h
    refine ⟨by linarith [this.2], by linarith [this.2], fun h' => ?_⟩
    rw [h'] at this; exact absurd this.1 (by norm_num)
  obtain ⟨hIL, hVL⟩ := perron_logDeriv_hadamard (L0 χ hχ) hL0d hL0o hL00 2 hL0z x hx
    (by norm_num)
  obtain ⟨hIG, hVG⟩ := gamma_term x hx
  simp only [Complex.ofReal_ofNat] at hIL hVL
  -- pointwise decomposition of -L'/L
  have hdecomp : ∀ t : ℝ, -logDeriv χ.LFunction ((2 : ℂ) + t * I) * kern x 2 t =
      -(logDeriv (L0 χ hχ) ((2 : ℂ) + t * I) * kern x 2 t) +
        ((Real.log N - Real.log Real.pi) / 2 : ℝ) * kern x 2 t +
        (1 / 2) * digamma (((2 : ℂ) + t * I) / 2) * kern x 2 t := by
    intro t
    have hLne : χ.LFunction ((2 : ℂ) + t * I) ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) (by simp)
    have hdig := logDeriv_dirichletData_entireCompletion_eq_digamma χ hχ hne hLne
    rw [if_pos heven, add_zero] at hdig
    rw [hdig]; push_cast; ring
  have hK := integrable_kern hx0 (by norm_num : (0 : ℝ) < 2)
  have hsplit : ∫ t : ℝ, -logDeriv χ.LFunction ((2 : ℂ) + t * I) * kern x 2 t =
      -(∫ t : ℝ, logDeriv (L0 χ hχ) ((2 : ℂ) + t * I) * kern x 2 t) +
        ((Real.log N - Real.log Real.pi) / 2 : ℝ) * (∫ t : ℝ, kern x 2 t) +
        ∫ t : ℝ, (1 / 2) * digamma (((2 : ℂ) + t * I) / 2) * kern x 2 t := by
    simp_rw [hdecomp]
    have i1 : Integrable fun t : ℝ => -(logDeriv (L0 χ hχ) ((2 : ℂ) + t * I) * kern x 2 t) :=
      hIL.neg
    have i2 : Integrable fun t : ℝ =>
        (((Real.log N - Real.log Real.pi) / 2 : ℝ) : ℂ) * kern x 2 t := hK.const_mul _
    have i12 : Integrable fun t : ℝ => -(logDeriv (L0 χ hχ) ((2 : ℂ) + t * I) * kern x 2 t) +
        (((Real.log N - Real.log Real.pi) / 2 : ℝ) : ℂ) * kern x 2 t := i1.add i2
    rw [integral_add i12 hIG, integral_add i1 i2, integral_neg, integral_const_mul]
  rw [hsplit, hVL, hVG, integral_kern hx.le (by norm_num)] at hF
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := two_pi_ne
  apply mul_left_cancel₀ h2pi
  rw [← hF]
  simp only [Zeros, mult, L0]
  push_cast
  ring

/-- The zero sum of `L0` is bounded by Bach's sum. -/
lemma abs_re_zero_sum_le (x : ℝ) (hx : 1 ≤ x) :
    |(∑' ρ : Zeros χ hχ, (mult χ hχ ρ : ℂ) *
        (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))).re| ≤
      (Real.sqrt x + 1 / x) * ∑' ρ : Zeros χ hχ, mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ := by
  have hx0 : 0 < x := by linarith
  have hb : ∀ ρ : Zeros χ hχ, ‖(mult χ hχ ρ : ℂ) *
      (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))‖ ≤
      (Real.sqrt x + 1 / x) * (mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖) := by
    intro ρ
    have hre := zeros_re_eq_half χ hχ ρ.2
    have hpow : ‖(x : ℂ) ^ (ρ : ℂ)‖ = Real.sqrt x := by
      rw [norm_cpow_eq_rpow_re_of_pos hx0, hre, Real.sqrt_eq_rpow]
    rw [norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ mult χ hχ ρ from Nat.cast_nonneg _)]
    have hnum : ‖(x : ℂ) ^ (ρ : ℂ) - 1 / x‖ ≤ Real.sqrt x + 1 / x := by
      refine (norm_sub_le _ _).trans ?_
      rw [hpow, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hm : (0 : ℝ) ≤ mult χ hχ ρ := Nat.cast_nonneg _
    have hden : 0 ≤ ‖(ρ : ℂ) * (ρ + 1)‖ := norm_nonneg _
    rw [mul_div_assoc', show (Real.sqrt x + 1 / x) * (mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖) =
      mult χ hχ ρ * (Real.sqrt x + 1 / x) / ‖(ρ : ℂ) * (ρ + 1)‖ by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hm) hden
  have hsumB : Summable fun ρ : Zeros χ hχ => mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ :=
    summable_bach χ hχ
  have hsN := (hsumB.mul_left (Real.sqrt x + 1 / x)).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc _ ≤ ‖∑' ρ : Zeros χ hχ, (mult χ hχ ρ : ℂ) *
        (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' ρ : Zeros χ hχ, ‖(mult χ hχ ρ : ℂ) *
        (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))‖ := norm_tsum_le_tsum_norm hsN
    _ ≤ ∑' ρ : Zeros χ hχ, (Real.sqrt x + 1 / x) * (mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖) :=
        Summable.tsum_le_tsum hb hsN (hsumB.mul_left _)
    _ = _ := tsum_mul_left

include hχ in
/-- **The bound that replaces Lippmann–McGown Prop. 1(2)** (complete proof). For χ even, real (χ⁻¹ = χ), primitive, χ ≠ 1, and x > 1:
`∑_{n≤x} Λ(n) Re χ(n) (1 - n/x) ≥ -(√x + 1/x)((2/3) log N + 13/10) - log x`. -/
theorem fejer_lower_bound (hne : χ ≠ 1) (heven : χ.Even) (hreal : χ⁻¹ = χ) (x : ℝ) (hx : 1 < x) :
    -(Real.sqrt x + 1 / x) * ((2 / 3) * Real.log N + 13 / 10) - Real.log x ≤
      ∑ n ∈ Finset.Iic ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (χ n).re * (1 - n / x) := by
  have hx0 : 0 < x := by linarith
  have hEF := explicit_formula_fejer χ hχ hne heven x hx
  -- the three real factors, written as coercions before taking real parts
  have c1 : (1 : ℂ) - 1 / (x : ℂ) = ((1 - 1 / x : ℝ) : ℂ) := by push_cast; ring
  have c2 : (Real.log x : ℂ) - 1 + 1 / (x : ℂ) = ((Real.log x - 1 + 1 / x : ℝ) : ℂ) := by
    push_cast; ring
  have c3 : -((Real.eulerMascheroniConstant : ℂ) / 2) =
      ((-(Real.eulerMascheroniConstant / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2, c3] at hEF
  replace hEF := congrArg Complex.re hEF
  have hlhs : (∑ n ∈ Finset.Iic ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
      (1 - n / x)).re =
      ∑ n ∈ Finset.Iic ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (χ n).re * (1 - n / x) := by
    rw [Complex.re_sum]; congr 1; ext n
    rw [show (1 : ℂ) - n / x = ((1 - n / x : ℝ) : ℂ) by push_cast; ring]
    simp [Complex.mul_re]
  rw [hlhs] at hEF
  -- Re B ≤ 0
  have hB : (logDeriv (L0 χ hχ) 0).re ≤ 0 := by
    rw [step6_re_B χ hχ]
    refine neg_nonpos.mpr (tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _) ?_)
    have hre := zeros_re_eq_half χ hχ ρ.2
    rw [one_div, inv_re]; exact div_nonneg (by rw [hre]; norm_num) (normSq_nonneg _)
  -- zero sum of L0
  have hZ := abs_re_zero_sum_le χ hχ x hx.le
  have hbach := bach_bound χ hχ hne heven
  -- gamma zero sum has Re ≤ 0
  have hG : (∑' ρ : (MeromorphicOn.divisor hG Set.univ).support,
      (((MeromorphicOn.divisor hG Set.univ ρ).toNat : ℕ) : ℂ) *
        (((x : ℂ) ^ (ρ : ℂ) - 1 / x) / ((ρ : ℂ) * (ρ + 1)))).re ≤ 0 := by
    rw [Complex.re_tsum (gamma_zero_sum_summable x hx)]
    exact tsum_nonpos fun ρ => re_gamma_zero_term_nonpos x hx.le ρ
  -- constants
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ := log_pi_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have h1x : 0 ≤ 1 - 1 / x := by rw [sub_nonneg, div_le_one hx0]; linarith
  have hsq : 0 ≤ Real.sqrt x + 1 / x := by positivity
  have hZ' := (abs_le.mp hZ).2
  have hbach' : (Real.sqrt x + 1 / x) *
      ∑' ρ : Zeros χ hχ, mult χ hχ ρ / ‖(ρ : ℂ) * (ρ + 1)‖ ≤
      (Real.sqrt x + 1 / x) * ((2 / 3) * Real.log N + 13 / 10) :=
    mul_le_mul_of_nonneg_left hbach hsq
  simp only [Complex.add_re, Complex.sub_re, Complex.re_mul_ofReal, Complex.neg_re,
    Complex.ofReal_re] at hEF
  have hc : 0 ≤ (1 - 1 / x) * (1 - Real.eulerMascheroniConstant / 2 - Real.log Real.pi / 2) :=
    mul_nonneg h1x (by linarith)
  nlinarith [hEF, hB, hZ', hbach', hG, hc, mul_nonneg h1x hlogN]

include hχ in
/-- **Lemma A input** in the form the paper uses (complete proof):
for `s ≥ 2` (so `x = s² > 1`) the bound with `B' = (s + 1/s²)((2/3) log N + 13/10) + log s²`. -/
theorem lemmaA_input (hne : χ ≠ 1) (heven : χ.Even) (hreal : χ⁻¹ = χ) (s : ℕ) (hs : 2 ≤ s) :
    -(((s : ℝ) + 1 / (s : ℝ) ^ 2) * ((2 / 3) * Real.log N + 13 / 10) +
        Real.log ((s : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Iic ⌊((s : ℝ) ^ 2)⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * (χ n).re *
        (1 - n / ((s : ℝ) ^ 2)) := by
  have hs1 : (1 : ℝ) < (s : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  have h := fejer_lower_bound χ hχ hne heven hreal ((s : ℝ) ^ 2) hs1
  rw [Real.sqrt_sq (Nat.cast_nonneg s)] at h
  linarith

end Erdos1141

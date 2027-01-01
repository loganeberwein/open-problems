/-
Erdős #1141 — Perron integrals for the Fejér weight, by Mellin inversion (no contour argument).

UNCHECKED: written against Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0 sources, not compiled.
Status per declaration: see the docstrings. No `sorry` in this file.

Mathlib lemmas used:
  `mellinInv_mellin_eq`               (Mathlib/Analysis/MellinInversion.lean)
  `hasMellin_cpow_Ioc`, `hasMellin_sub`, `hasMellin_add`, `MellinConvergent.const_smul`,
  `mellin_const_smul`, `mellinInv`, `mellin`, `HasMellin`, `Complex.VerticalIntegrable`
                                      (Mathlib/Analysis/MellinTransform.lean)
  `integrable_inv_one_add_sq`         (Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean)
  `Complex.inv_cpow`, `Complex.cpow_neg`, `Complex.arg_ofReal_of_nonneg`,
  `Complex.normSq_add_mul_I`, `Complex.sq_norm`, `Complex.abs_re_le_norm`,
  `continuousAt_ofReal_cpow_const`, `IntegrableOn.congr_fun`, `setIntegral_congr_fun`,
  `Integrable.mono'`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`.
-/
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Complex Filter Topology

namespace Erdos1141

/-! ### Kernel bounds on a vertical line -/

/-- For `s = c + it` with `c > 0`: `‖s‖² = c² + t²` and `c ≤ ‖s‖`. -/
lemma norm_sq_vertical (c t : ℝ) : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, normSq_add_mul_I]

lemma norm_vertical_le_succ {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ := by
  have h1 : (c : ℂ) + t * I + 1 = ((c + 1 : ℝ) : ℂ) + t * I := by push_cast; ring
  have ha := norm_sq_vertical c t
  have hb : ‖(c : ℂ) + t * I + 1‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
    rw [h1, norm_sq_vertical]
  have hle : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [ha, hb]; nlinarith
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp hle

lemma c_le_norm_vertical (c t : ℝ) : c ≤ ‖(c : ℂ) + t * I‖ := by
  have := Complex.abs_re_le_norm ((c : ℂ) + t * I)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self,
    add_zero] at this
  exact (le_abs_self c).trans this

/-- The Fejér kernel `1/(s(s+1))` on `Re s = c > 0` is dominated by `K (1+t²)⁻¹`. -/
lemma norm_fejer_kernel_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ ≤ (2 + 2 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
  set s : ℂ := (c : ℂ) + t * I with hs
  have hpos : 0 < ‖s‖ := lt_of_lt_of_le hc (c_le_norm_vertical c t)
  have hsucc : ‖s‖ ≤ ‖s + 1‖ := norm_vertical_le_succ hc t
  have hsq : ‖s‖ ^ 2 = c ^ 2 + t ^ 2 := norm_sq_vertical c t
  rw [norm_div, norm_one, norm_mul]
  have h1 : 1 / (‖s‖ * ‖s + 1‖) ≤ 1 / ‖s‖ ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  refine h1.trans ?_
  rw [hsq, one_div, inv_le_iff_one_le_mul₀' (by positivity)]
  have hc2 : 0 < c ^ 2 := by positivity
  have key : (1 + t ^ 2) ≤ (2 + 2 / c ^ 2) * (c ^ 2 + t ^ 2) := by
    have : (2 / c ^ 2) * (c ^ 2 + t ^ 2) = 2 + 2 * t ^ 2 / c ^ 2 := by field_simp
    nlinarith [div_nonneg (mul_nonneg zero_le_two (sq_nonneg t)) hc2.le, sq_nonneg t]
  have hpos2 : 0 < 1 + t ^ 2 := by positivity
  calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ hpos2.ne').symm
    _ ≤ ((2 + 2 / c ^ 2) * (c ^ 2 + t ^ 2)) * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right key (inv_nonneg.mpr hpos2.le)
    _ = (c ^ 2 + t ^ 2) * ((2 + 2 / c ^ 2) * (1 + t ^ 2)⁻¹) := by ring

/-- `(y⁻¹)^(-s) = y^s` for `y > 0`. -/
lemma inv_ofReal_cpow_neg {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
  have harg : (y : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm
  rw [ofReal_inv, inv_cpow _ _ harg, cpow_neg, inv_inv]

/-! ### The Fejér Perron integral -/

/-- `u ↦ max 0 (1 - u)`, whose Mellin transform is `1/(s(s+1))`. -/
noncomputable def fejerF (u : ℝ) : ℂ := ((max 0 (1 - u) : ℝ) : ℂ)

lemma fejerF_eqOn : EqOn fejerF
    (fun t => indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) t -
      indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) (Ioi 0) := by
  intro t ht
  simp only [fejerF]
  by_cases h : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, max_eq_right (by linarith), cpow_zero, cpow_one]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun hm => h hm.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp

lemma hasMellin_fejerF {s : ℂ} (hs : 0 < s.re) : HasMellin fejerF s (1 / (s * (s + 1))) := by
  have h0 := hasMellin_cpow_Ioc (0 : ℂ) (s := s) (by simpa using hs)
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hd := hasMellin_sub h0.1 h1.1
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hEq : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • fejerF t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) t -
        indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t)) (Ioi 0) :=
    fun t ht => by simp only [fejerF_eqOn ht]
  refine ⟨?_, ?_⟩
  · have := hd.1
    unfold MellinConvergent at this ⊢
    exact this.congr_fun hEq.symm measurableSet_Ioi
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq, ← mellin, hd.2, h0.2, h1.2]
    field_simp
    ring

lemma verticalIntegrable_fejer {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2 + 2 / c ^ 2)) ?_
    (Eventually.of_forall fun t => norm_fejer_kernel_le hc t)
  refine Continuous.aestronglyMeasurable ?_
  refine continuous_const.div (by fun_prop) fun t => mul_ne_zero ?_ ?_
  · intro h; have := c_le_norm_vertical c t; rw [h, norm_zero] at this; linarith
  · intro h; have h2 := (c_le_norm_vertical c t).trans (norm_vertical_le_succ hc t)
    rw [h, norm_zero] at h2; linarith

/-- **Perron formula for the Fejér weight** (complete proof, unchecked).
For `y > 0`, `c > 0`: `(1/2π) ∫ y^{c+it} / ((c+it)(c+it+1)) dt = max 0 (1 - 1/y)`.
Proof: Mellin inversion (`mellinInv_mellin_eq`) for `fejerF` at `x = y⁻¹`. -/
theorem perron_fejer (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) = (max 0 (1 - 1 / y) : ℝ) := by
  have hcre : ∀ t : ℝ, 0 < ((c : ℂ) + t * I).re := fun t => by simpa using hc
  have hM : ∀ t : ℝ, mellin fejerF ((c : ℂ) + t * I) =
      1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t => (hasMellin_fejerF (hcre t)).2
  have hconv : MellinConvergent fejerF c := (hasMellin_fejerF (by simpa using hc)).1
  have hVI : VerticalIntegrable (mellin fejerF) c := by
    unfold VerticalIntegrable
    simp_rw [hM]
    exact verticalIntegrable_fejer hc
  have hcont : ContinuousAt fejerF y⁻¹ := by unfold fejerF; fun_prop
  have key := mellinInv_mellin_eq c fejerF (inv_pos.mpr hy) hconv hVI hcont
  rw [mellinInv] at key
  simp_rw [hM, inv_ofReal_cpow_neg hy, smul_eq_mul, mul_one_div] at key
  rw [fejerF, ← one_div] at key
  rw [← key, Complex.real_smul]
  push_cast
  ring

/-! ### Perron integral with one extra simple pole -/

/-- The function whose Mellin transform is `1/(s(s+1)(s-a))`. -/
noncomputable def poleF (a : ℂ) (u : ℝ) : ℂ :=
  (1 / (a * (a + 1))) • indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (-a)) u -
    (1 / a) • indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) u +
    (1 / (a + 1)) • indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u

lemma hasMellin_poleF {a s : ℂ} (h0 : 0 < s.re) (ha : a.re < s.re) (ha0 : a ≠ 0)
    (ha1 : a + 1 ≠ 0) :
    HasMellin (poleF a) s (1 / (s * (s + 1) * (s - a))) := by
  have hA := hasMellin_cpow_Ioc (-a) (s := s) (by simp; linarith)
  have hB := hasMellin_cpow_Ioc (0 : ℂ) (s := s) (by simpa using h0)
  have hC := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have cA := hA.1.const_smul (1 / (a * (a + 1)))
  have cB := hB.1.const_smul (1 / a)
  have cC := hC.1.const_smul (1 / (a + 1))
  have hAB := hasMellin_sub cA cB
  have hABC := hasMellin_add hAB.1 cC
  have hs0 : s ≠ 0 := by rintro rfl; simp at h0
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsa : s - a ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  refine ⟨hABC.1, ?_⟩
  rw [show poleF a = fun t => ((1 / (a * (a + 1))) • indicator (Ioc 0 1)
      (fun t : ℝ => (t : ℂ) ^ (-a)) t - (1 / a) • indicator (Ioc 0 1)
      (fun t : ℝ => (t : ℂ) ^ (0 : ℂ)) t) + (1 / (a + 1)) • indicator (Ioc 0 1)
      (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t from rfl, hABC.2, hAB.2,
    mellin_const_smul, mellin_const_smul, mellin_const_smul, hA.2, hB.2, hC.2]
  simp only [smul_eq_mul, sub_neg_eq_add, add_zero, ← sub_eq_add_neg]
  field_simp
  ring

lemma poleF_eq_near {a : ℂ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    poleF a =ᶠ[𝓝 x] fun u : ℝ => (1 / (a * (a + 1))) * (u : ℂ) ^ (-a) - 1 / a +
      (1 / (a + 1)) * (u : ℂ) := by
  filter_upwards [Ioo_mem_nhds hx0 hx1] with u hu
  have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  simp only [poleF, indicator_of_mem hm, cpow_zero, cpow_one, smul_eq_mul, mul_one]

/-- **Perron formula with an extra simple pole** (complete proof, unchecked).
For `y > 1`, `c > max 0 (Re a)`, `a ∉ {0, -1}`:
`(1/2π) ∫ y^s / (s(s+1)(s-a)) dt = y^a/(a(a+1)) - 1/a + 1/(y(a+1))`, `s = c + it`.
STATEMENT CHANGE: hypothesis `1 < y` instead of `1 ≤ y` (continuity of `poleF` at `y⁻¹` is then
interior to `(0,1)`); every use in the explicit formula has `y = x ≥ 2`. -/
theorem perron_pole (y c : ℝ) (hy : 1 < y) (a : ℂ) (hc : max 0 a.re < c) (ha0 : a ≠ 0)
    (ha1 : a ≠ -1) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I - a)) =
      (y : ℂ) ^ a / (a * (a + 1)) - 1 / a + 1 / (y * (a + 1)) := by
  have hy0 : 0 < y := by linarith
  have hc0 : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hca : a.re < c := lt_of_le_of_lt (le_max_right _ _) hc
  have ha1' : a + 1 ≠ 0 := fun h => ha1 (eq_neg_of_add_eq_zero_left h)
  have hcre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t => by simp
  have hM : ∀ t : ℝ, mellin (poleF a) ((c : ℂ) + t * I) =
      1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) * ((c : ℂ) + t * I - a)) := fun t =>
    (hasMellin_poleF (by rw [hcre]; exact hc0) (by rw [hcre]; exact hca) ha0 ha1').2
  have hconv : MellinConvergent (poleF a) c :=
    (hasMellin_poleF (by simpa using hc0) (by simpa using hca) ha0 ha1').1
  have hVI : VerticalIntegrable (mellin (poleF a)) c := by
    unfold VerticalIntegrable
    simp_rw [hM]
    have hδ : 0 < c - a.re := by linarith
    refine Integrable.mono' ((verticalIntegrable_fejer hc0).norm.const_mul (1 / (c - a.re)))
      ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable (continuous_const.div (by fun_prop) fun t => ?_)
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h; have := c_le_norm_vertical c t; rw [h, norm_zero] at this; linarith
      · intro h; have h2 := (c_le_norm_vertical c t).trans (norm_vertical_le_succ hc0 t)
        rw [h, norm_zero] at h2; linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    · have hsa : c - a.re ≤ ‖(c : ℂ) + t * I - a‖ := by
        have := Complex.re_le_norm ((c : ℂ) + t * I - a); simpa using this
      rw [mul_assoc, one_div_mul_eq_div, norm_div, norm_div, norm_one, norm_mul, norm_one,
        norm_mul, mul_comm (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖), ← div_div,
        one_div_div, div_div]
      have hpos : 0 < ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
        have := c_le_norm_vertical c t
        have := (c_le_norm_vertical c t).trans (norm_vertical_le_succ hc0 t)
        positivity
      rw [div_le_div_iff₀ (by nlinarith [hsa]) (by positivity)]
      nlinarith [hsa]
  have hxy0 : 0 < y⁻¹ := inv_pos.mpr hy0
  have hxy1 : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy
  have hcont : ContinuousAt (poleF a) y⁻¹ := by
    refine ContinuousAt.congr ?_ (poleF_eq_near hxy0 hxy1).symm
    have := continuousAt_ofReal_cpow_const y⁻¹ (-a) (Or.inr hxy0.ne')
    fun_prop
  have key := mellinInv_mellin_eq c (poleF a) hxy0 hconv hVI hcont
  rw [mellinInv] at key
  simp_rw [hM, inv_ofReal_cpow_neg hy0, smul_eq_mul, mul_one_div] at key
  rw [(poleF_eq_near hxy0 hxy1).eq_of_nhds, inv_ofReal_cpow_neg hy0] at key
  rw [Complex.real_smul] at key
  push_cast at key ⊢
  rw [key]
  field_simp
  ring

end Erdos1141

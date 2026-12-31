import SquareCover.Sound.Defs
import Mathlib.LinearAlgebra.Determinant

/-! Lemma H5: the area of a right-angled cone cut by a horizontal and a vertical line.  No integrals: a right triangle is half a square. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

theorem vol_line (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  let f : ℝ × ℝ →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ
  have hf : ∀ p, f p = a * p.1 + b * p.2 := fun p => by simp [f]
  have h0 : volume ((LinearMap.ker f : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ)) = 0 := by
    refine Measure.addHaar_submodule _ _ fun ht => ?_
    have h1 : ((1, 0) : ℝ × ℝ) ∈ LinearMap.ker f := by rw [ht]; trivial
    have h2 : ((0, 1) : ℝ × ℝ) ∈ LinearMap.ker f := by rw [ht]; trivial
    rw [LinearMap.mem_ker, hf] at h1 h2
    simp at h1 h2
    exact h.elim (fun g => g h1) (fun g => g h2)
  by_cases hc : ∃ q : ℝ × ℝ, a * q.1 + b * q.2 = c
  · obtain ⟨q, hq⟩ := hc
    rw [← h0, ← measure_preimage_add volume (-q) (LinearMap.ker f : Set (ℝ × ℝ))]
    congr 1; ext p
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hf, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    constructor <;> intro k <;> linarith
  · rw [show {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = ∅ from eq_empty_iff_forall_notMem.2 fun p hp => hc ⟨p, hp⟩]; exact measure_empty

theorem vol_diag {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) (A : Set (ℝ × ℝ)) :
    volume {p : ℝ × ℝ | (r * p.1, t * p.2) ∈ A} = ENNReal.ofReal |(r * t)⁻¹| * volume A := by
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap (r • LinearMap.id) (t • LinearMap.id)
  have hd : LinearMap.det f = r * t := by simp [f, LinearMap.det_prodMap]
  have := Measure.addHaar_preimage_linearMap volume (f := f) (by rw [hd]; exact mul_ne_zero hr ht) A
  rw [hd] at this
  rw [← this]; rfl

theorem meas_tri : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

theorem vol_tri : volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} = ENNReal.ofReal (1 / 2) := by
  set T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} with hT
  have sq : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  set T' : Set (ℝ × ℝ) := {p | (1 - p.1, 1 - p.2) ∈ T} with hT'
  have e : volume T' = volume T := by
    have h1 := vol_diag (r := -1) (t := -1) (by norm_num) (by norm_num) {p : ℝ × ℝ | (1, 1) + p ∈ T}
    have h2 : volume {p : ℝ × ℝ | (1, 1) + p ∈ T} = volume T := measure_preimage_add volume (1, 1) T
    rw [h2] at h1
    norm_num at h1
    rw [← h1]; congr 1
  have m : MeasurableSet T := meas_tri
  have m' : MeasurableSet T' := (show Measurable fun p : ℝ × ℝ => (1 - p.1, 1 - p.2) by fun_prop) m
  have u : T ∪ T' = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [hT, hT', mem_union, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨a, b⟩, c, d⟩
      rcases le_total (x + y) 1 with k | k
      · exact .inl ⟨a, c, k⟩
      · exact .inr ⟨by linarith, by linarith, by linarith⟩
  have i : volume (T ∩ T') = 0 := by
    refine measure_mono_null (fun p hp => ?_) (vol_line 1 1 1 (.inl one_ne_zero))
    obtain ⟨⟨_, _, a⟩, _, _, b⟩ := hp
    simp only [mem_ofPred_eq] at *; linarith
  have k := measure_union_add_inter (μ := volume) T m'
  rw [u, i, sq, e, add_zero, ← two_mul] at k
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  exact k.symm

/-- A right triangle with its right angle at `(x₀, y₀)` and legs `|1/r|`, `|1/t|`. -/
theorem vol_right {r t : ℝ} (hr : r ≠ 0) (ht : t ≠ 0) (x₀ y₀ : ℝ) :
    volume {p : ℝ × ℝ | 0 ≤ r * (p.1 - x₀) ∧ 0 ≤ t * (p.2 - y₀) ∧ r * (p.1 - x₀) + t * (p.2 - y₀) ≤ 1} = ENNReal.ofReal (|(r * t)⁻¹| / 2) := by
  rw [div_eq_mul_one_div, ENNReal.ofReal_mul (abs_nonneg _), ← vol_tri, ← vol_diag hr ht,
    ← measure_preimage_add volume (-(x₀, y₀)) {p : ℝ × ℝ | (r * p.1, t * p.2) ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}}]
  congr 1; ext p
  have e1 : (-(x₀, y₀) + p : ℝ × ℝ).1 = p.1 - x₀ := by simp [sub_eq_neg_add]
  have e2 : (-(x₀, y₀) + p : ℝ × ℝ).2 = p.2 - y₀ := by simp [sub_eq_neg_add]
  simp only [mem_ofPred_eq, mem_preimage, e1, e2]

theorem div_nn {a g : ℝ} (g0 : 0 < g) : 0 ≤ a / g ↔ 0 ≤ a :=
  ⟨fun h => by have := mul_nonneg h g0.le; rwa [div_mul_cancel₀ _ g0.ne'] at this, fun h => div_nonneg h g0.le⟩

/-- The cone spanned by `(c,s)` and `(-s,c)`, cut by `x ≤ X`, `y ≤ Y`. -/
def tipSet (c s X Y : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 * c + p.2 * s ∧ 0 ≤ -p.1 * s + p.2 * c ∧ p.1 ≤ X ∧ p.2 ≤ Y}

section
variable {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
include hc hs

/-- The part of the cone to the right of `X ≥ 0`. -/
theorem vol_E {X : ℝ} (Y : ℝ) (hX : 0 ≤ X) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 * c + p.2 * s ∧ 0 ≤ -p.1 * s + p.2 * c ∧ X ≤ p.1 ∧ p.2 ≤ Y} =
      ENNReal.ofReal (max 0 (Y * c - X * s) ^ 2 / (2 * s * c)) := by
  rcases le_or_gt (Y * c - X * s) 0 with g | g
  · rw [max_eq_left g]
    rw [show (0 : ℝ) ^ 2 / (2 * s * c) = 0 by simp, ENNReal.ofReal_zero]
    refine measure_mono_null (fun p hp => ?_) (vol_line 1 0 X (.inl one_ne_zero))
    obtain ⟨_, a, b, d⟩ := hp
    have : p.1 * s ≤ X * s := by nlinarith
    have := le_of_mul_le_mul_right this hs
    simp only [mem_ofPred_eq]; linarith
  · rw [max_eq_right g.le]
    have k := vol_right (r := s / (Y * c - X * s)) (t := -c / (Y * c - X * s)) (by positivity) (div_ne_zero (by linarith) g.ne') X Y
    rw [show |(s / (Y * c - X * s) * (-c / (Y * c - X * s)))⁻¹| / 2 = (Y * c - X * s) ^ 2 / (2 * s * c) by
      rw [show s / (Y * c - X * s) * (-c / (Y * c - X * s)) = -(s * c / (Y * c - X * s) ^ 2) by field_simp, inv_neg, abs_neg,
        abs_of_pos (by positivity)]
      field_simp] at k
    rw [← k]; congr 1; ext p
    simp only [mem_ofPred_eq]
    have e : s / (Y * c - X * s) * (p.1 - X) + -c / (Y * c - X * s) * (p.2 - Y) = (s * (p.1 - X) - c * (p.2 - Y)) / (Y * c - X * s) := by ring
    rw [e, div_le_one g, div_mul_eq_mul_div, div_mul_eq_mul_div, div_nn g, div_nn g]
    constructor
    · rintro ⟨_, a, b, d⟩
      exact ⟨mul_nonneg hs.le (by linarith), by nlinarith, by linarith⟩
    · rintro ⟨a, b, d⟩
      have a := nonneg_of_mul_nonneg_right a hs
      have b : 0 ≤ Y - p.2 := by by_contra hh; nlinarith
      have x0 : 0 ≤ p.1 := by linarith
      have y1 : 0 ≤ -p.1 * s + p.2 * c := by linarith
      have y0 : 0 ≤ p.2 := by by_contra hh; nlinarith [mul_nonneg x0 hs.le]
      exact ⟨by positivity, y1, by linarith, by linarith⟩

/-- The part of the cone to the left of `X ≤ 0`. -/
theorem vol_G {X : ℝ} (Y : ℝ) (hX : X ≤ 0) : volume (tipSet c s X Y) = ENNReal.ofReal (max 0 (Y * s + X * c) ^ 2 / (2 * s * c)) := by
  unfold tipSet
  rcases le_or_gt (Y * s + X * c) 0 with g | g
  · rw [max_eq_left g]
    rw [show (0 : ℝ) ^ 2 / (2 * s * c) = 0 by simp, ENNReal.ofReal_zero]
    refine measure_mono_null (fun p hp => ?_) (vol_line 1 0 X (.inl one_ne_zero))
    obtain ⟨a, _, b, d⟩ := hp
    have : X * c ≤ p.1 * c := by nlinarith
    have := le_of_mul_le_mul_right this hc
    simp only [mem_ofPred_eq]; linarith
  · rw [max_eq_right g.le]
    have k := vol_right (r := -c / (Y * s + X * c)) (t := -s / (Y * s + X * c)) (div_ne_zero (by linarith) g.ne') (div_ne_zero (by linarith) g.ne') X Y
    rw [show |(-c / (Y * s + X * c) * (-s / (Y * s + X * c)))⁻¹| / 2 = (Y * s + X * c) ^ 2 / (2 * s * c) by
      rw [show -c / (Y * s + X * c) * (-s / (Y * s + X * c)) = s * c / (Y * s + X * c) ^ 2 by field_simp, abs_of_pos (by positivity)]
      field_simp] at k
    rw [← k]; congr 1; ext p
    simp only [mem_ofPred_eq]
    have e : -c / (Y * s + X * c) * (p.1 - X) + -s / (Y * s + X * c) * (p.2 - Y) = (-c * (p.1 - X) - s * (p.2 - Y)) / (Y * s + X * c) := by ring
    rw [e, div_le_one g, div_mul_eq_mul_div, div_mul_eq_mul_div, div_nn g, div_nn g]
    constructor
    · rintro ⟨a, _, b, d⟩
      exact ⟨by nlinarith, by nlinarith, by linarith⟩
    · rintro ⟨a, b, d⟩
      have a : 0 ≤ X - p.1 := by by_contra hh; nlinarith
      have b : 0 ≤ Y - p.2 := by by_contra hh; nlinarith
      have x0 : p.1 ≤ 0 := by linarith
      have y1 : 0 ≤ p.1 * c + p.2 * s := by linarith
      have y0 : 0 ≤ p.2 := by by_contra hh; nlinarith
      exact ⟨y1, by nlinarith, by linarith, by linarith⟩

theorem meas_tip (X Y : ℝ) : MeasurableSet (tipSet c s X Y) :=
  ((measurableSet_le measurable_const (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * c + p.2 * s)).inter
    ((measurableSet_le measurable_const (by fun_prop : Measurable fun p : ℝ × ℝ => -p.1 * s + p.2 * c)).inter
      ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_snd measurable_const))))

/-- Splitting the cone at `x = X`. -/
theorem vol_split (X Y : ℝ) : volume {p : ℝ × ℝ | 0 ≤ p.1 * c + p.2 * s ∧ 0 ≤ -p.1 * s + p.2 * c ∧ p.2 ≤ Y} =
    volume (tipSet c s X Y) + volume {p : ℝ × ℝ | 0 ≤ p.1 * c + p.2 * s ∧ 0 ≤ -p.1 * s + p.2 * c ∧ X ≤ p.1 ∧ p.2 ≤ Y} := by
  have h := measure_union_add_inter' (μ := volume) (meas_tip hc hs X Y)
    {p : ℝ × ℝ | 0 ≤ p.1 * c + p.2 * s ∧ 0 ≤ -p.1 * s + p.2 * c ∧ X ≤ p.1 ∧ p.2 ≤ Y}
  have i : volume (tipSet c s X Y ∩ {p : ℝ × ℝ | 0 ≤ p.1 * c + p.2 * s ∧ 0 ≤ -p.1 * s + p.2 * c ∧ X ≤ p.1 ∧ p.2 ≤ Y}) = 0 := by
    refine measure_mono_null (fun p hp => ?_) (vol_line 1 0 X (.inl one_ne_zero))
    obtain ⟨⟨_, _, a, _⟩, _, _, b, _⟩ := hp
    simp only [mem_ofPred_eq]; linarith
  rw [← h, i, add_zero]
  congr 1; ext p
  simp only [tipSet, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, d⟩
    exact (le_total p.1 X).elim (fun k => .inl ⟨a, b, k, d⟩) (fun k => .inr ⟨a, b, k, d⟩)
  · rintro (⟨a, b, _, d⟩ | ⟨a, b, _, d⟩) <;> exact ⟨a, b, d⟩

/-- **Lemma H5.** -/
theorem lemmaH5 {X Y : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hY : 0 < Y) :
    (volume (tipSet c s X Y)).toReal =
      if 0 ≤ X then (Y ^ 2 - max 0 (Y * c - X * s) ^ 2) / (2 * s * c) else max 0 (Y * s + X * c) ^ 2 / (2 * s * c) := by
  split_ifs with hX
  · have a := vol_split hc hs X Y
    rw [vol_split hc hs 0 Y, vol_G hc hs Y le_rfl, vol_E hc hs Y le_rfl, vol_E hc hs Y hX] at a
    simp only [zero_mul, add_zero, sub_zero] at a
    rw [max_eq_right (by positivity), max_eq_right (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at a
    have ht : volume (tipSet c s X Y) ≠ ⊤ := fun ht => by rw [ht, top_add] at a; exact ENNReal.ofReal_ne_top a
    have b := congrArg ENNReal.toReal a
    rw [ENNReal.toReal_add ht ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at b
    have e : (Y * s) ^ 2 / (2 * s * c) + (Y * c) ^ 2 / (2 * s * c) = Y ^ 2 / (2 * s * c) := by
      rw [← add_div]; congr 1; linear_combination Y ^ 2 * h1
    rw [sub_div]; linarith
  · rw [vol_G hc hs Y (not_le.1 hX).le, ENNReal.toReal_ofReal (by positivity)]

end

end SquareCover.Sound

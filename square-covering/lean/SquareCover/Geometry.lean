/-
  Chords and areas of a tilted rectangle.
-/
import SquareCover.GeneralK
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SquareCover.Geo

open MeasureTheory Set SquareCover

/-- Open rectangle with centre `z`, axes `(c, s)`, `(-s, c)`, half widths `a`, `b`. -/
def rect (z : ℝ × ℝ) (c s a b : ℝ) : Set (ℝ × ℝ) := {p | |uc z c s p| < a ∧ |vc z c s p| < b}

theorem openSq_eq_rect (z : ℝ × ℝ) (c s : ℝ) : openSq 1 z c s = rect z c s (1/2) (1/2) := rfl

theorem rect_measurable (z : ℝ × ℝ) (c s a b : ℝ) : MeasurableSet (rect z c s a b) := by
  have h1 : Continuous fun p => |uc z c s p| := by unfold uc; fun_prop
  have h2 : Continuous fun p => |vc z c s p| := by unfold vc; fun_prop
  exact ((isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)).measurableSet

theorem rect_bdd {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) (a b : ℝ) :
    rect z c s a b ⊆ Icc (z.1 - (|a| + |b|)) (z.1 + (|a| + |b|))
      ×ˢ Icc (z.2 - (|a| + |b|)) (z.2 + (|a| + |b|)) := by
  intro p hp
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s])
  have hs : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg c])
  have h1 : |uc z c s p| ≤ |a| := le_trans hp.1.le (le_abs_self a)
  have h2 : |vc z c s p| ≤ |b| := le_trans hp.2.le (le_abs_self b)
  have ex : p.1 - z.1 = uc z c s p * c - vc z c s p * s := by
    unfold uc vc; linear_combination (-(p.1 - z.1)) * hu
  have ey : p.2 - z.2 = uc z c s p * s + vc z c s p * c := by
    unfold uc vc; linear_combination (-(p.2 - z.2)) * hu
  have m : ∀ x y : ℝ, |y| ≤ 1 → |x * y| ≤ |x| := fun x y hy => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy
  have bx : |p.1 - z.1| ≤ |a| + |b| := by
    rw [ex]
    exact le_trans (abs_sub _ _) (add_le_add (le_trans (m _ _ hc) h1) (le_trans (m _ _ hs) h2))
  have by' : |p.2 - z.2| ≤ |a| + |b| := by
    rw [ey]
    exact le_trans (abs_add_le _ _) (add_le_add (le_trans (m _ _ hs) h1) (le_trans (m _ _ hc) h2))
  have X := abs_le.1 bx
  have Y := abs_le.1 by'
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem rect_volume_ne_top {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) (a b : ℝ) :
    volume (rect z c s a b) ≠ ⊤ :=
  ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    (measure_mono (rect_bdd hu z a b))

/-! ### Sections -/

/-- Lower and upper end (relative to `z.2`) of the chord on the vertical line at signed distance
`d` from the centre. -/
noncomputable def lo (c s a b d : ℝ) : ℝ := max ((-a - d * c) / s) ((d * s - b) / c)
noncomputable def hi (c s a b d : ℝ) : ℝ := min ((a - d * c) / s) ((d * s + b) / c)

theorem vsection {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (z : ℝ × ℝ) (a b x y : ℝ) :
    (x, y) ∈ rect z c s a b ↔ y ∈ Ioo (z.2 + lo c s a b (x - z.1)) (z.2 + hi c s a b (x - z.1)) := by
  have h1 : z.2 + lo c s a b (x - z.1) < y ↔ lo c s a b (x - z.1) < y - z.2 := by
    constructor <;> intro h <;> linarith
  have h2 : y < z.2 + hi c s a b (x - z.1) ↔ y - z.2 < hi c s a b (x - z.1) := by
    constructor <;> intro h <;> linarith
  rw [mem_Ioo, h1, h2]
  simp only [rect, uc, vc, mem_setOf_eq, abs_lt, lo, hi, max_lt_iff, lt_min_iff,
    div_lt_iff₀ hs, lt_div_iff₀ hs, div_lt_iff₀ hc, lt_div_iff₀ hc]
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exchanging the coordinates exchanges `c` and `s`. -/
theorem swap_mem (z : ℝ × ℝ) (c s a b : ℝ) (p : ℝ × ℝ) :
    p.swap ∈ rect z c s a b ↔ p ∈ rect z.swap s c a b := by
  have h1 : uc z c s p.swap = uc z.swap s c p := by
    simp only [uc, Prod.fst_swap, Prod.snd_swap]; ring
  have h2 : vc z c s p.swap = -vc z.swap s c p := by
    simp only [vc, Prod.fst_swap, Prod.snd_swap]; ring
  simp only [rect, mem_setOf_eq, h1, h2, abs_neg]

theorem hsection {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (z : ℝ × ℝ) (a b x y : ℝ) :
    (x, y) ∈ rect z c s a b ↔ x ∈ Ioo (z.1 + lo s c a b (y - z.2)) (z.1 + hi s c a b (y - z.2)) := by
  have := swap_mem z c s a b (y, x)
  rw [Prod.swap_prod_mk] at this
  rw [this]
  exact vsection hs hc z.swap a b y x

/-! ### The trapezoid -/

noncomputable def psi (u : ℝ) : ℝ := max u 0
noncomputable def phi (u : ℝ) : ℝ := max u 0 ^ 2

/-- `2 s c` times the area below height `u` above the lowest vertex. -/
noncomputable def trap (p q u : ℝ) : ℝ := phi u - phi (u - p) - phi (u - q) + phi (u - p - q)

theorem trap_density (p q u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    psi u - psi (u - p) - psi (u - q) + psi (u - p - q)
      = max 0 (min (min u (p + q - u)) (min p q)) := by
  unfold psi
  have m : ∀ x : ℝ, (x ≤ 0 ∧ max x 0 = 0) ∨ (0 ≤ x ∧ max x 0 = x) := fun x => by
    rcases le_total x 0 with h | h
    · exact Or.inl ⟨h, max_eq_right h⟩
    · exact Or.inr ⟨h, max_eq_left h⟩
  have key : max 0 (min (min u (p + q - u)) (min p q))
      = max (min (min u (p + q - u)) (min p q)) 0 := max_comm _ _
  rw [key]
  have mn : ∀ x y : ℝ, (x ≤ y ∧ min x y = x) ∨ (y ≤ x ∧ min x y = y) := fun x y => by
    rcases le_total x y with h | h
    · exact Or.inl ⟨h, min_eq_left h⟩
    · exact Or.inr ⟨h, min_eq_right h⟩
  rcases mn u (p + q - u) with ⟨_, e1⟩ | ⟨_, e1⟩ <;> rcases mn p q with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rw [e1, e2] <;>
    [rcases mn u p with ⟨_, e3⟩ | ⟨_, e3⟩;
     rcases mn u q with ⟨_, e3⟩ | ⟨_, e3⟩;
     rcases mn (p + q - u) p with ⟨_, e3⟩ | ⟨_, e3⟩;
     rcases mn (p + q - u) q with ⟨_, e3⟩ | ⟨_, e3⟩] <;>
    rw [e3] <;>
    rcases m u with ⟨_, f1⟩ | ⟨_, f1⟩ <;> rcases m (u - p) with ⟨_, f2⟩ | ⟨_, f2⟩ <;>
    rcases m (u - q) with ⟨_, f3⟩ | ⟨_, f3⟩ <;> rcases m (u - p - q) with ⟨_, f4⟩ | ⟨_, f4⟩ <;>
    rw [f1, f2, f3, f4] <;>
    first
    | linarith
    | (simp only [max_def]; split_ifs <;> linarith)

/-- Length of the horizontal section at height `y`. -/
noncomputable def len (z : ℝ × ℝ) (c s a b y : ℝ) : ℝ :=
  max 0 (hi s c a b (y - z.2) - lo s c a b (y - z.2))

theorem len_eq {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c ^ 2 + s ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ × ℝ) (y : ℝ) :
    len z c s a b y
      = (psi (y - (z.2 - (a * s + b * c))) - psi (y - (z.2 - (a * s + b * c)) - 2*a*s)
          - psi (y - (z.2 - (a * s + b * c)) - 2*b*c)
          + psi (y - (z.2 - (a * s + b * c)) - 2*a*s - 2*b*c)) / (s * c) := by
  have hsc : 0 < s * c := mul_pos hs hc
  set u := y - (z.2 - (a * s + b * c)) with hU
  set e := y - z.2 with he
  have eu : u = e + (a * s + b * c) := by rw [hU, he]; ring
  rw [trap_density (2*a*s) (2*b*c) u (by positivity) (by positivity)]
  have e1 : (a - e * s) / c - (-a - e * s) / c = (2*a*s) / (s * c) := by field_simp; ring
  have e2 : (a - e * s) / c - (e * c - b) / s = (2*a*s + 2*b*c - u) / (s * c) := by
    rw [eu]; field_simp; linear_combination (-e) * hu
  have e3 : (e * c + b) / s - (-a - e * s) / c = u / (s * c) := by
    rw [eu]; field_simp; linear_combination e * hu
  have e4 : (e * c + b) / s - (e * c - b) / s = (2*b*c) / (s * c) := by field_simp; ring
  have alg : ∀ x1 x2 y1 y2 : ℝ, min x1 x2 - max y1 y2
      = min (min (x2 - y1) (x1 - y2)) (min (x1 - y1) (x2 - y2)) := by
    intro x1 x2 y1 y2
    rcases le_total x1 x2 with h | h <;> rcases le_total y1 y2 with k | k <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, k] <;>
      (symm; simp only [min_def]; split_ifs <;> linarith)
  unfold len hi lo
  rw [← he, alg, e1, e2, e3, e4, min_div_div_right hsc.le, min_div_div_right hsc.le,
    min_div_div_right hsc.le, ← max_div_div_right hsc.le, zero_div]

/-! ### Integrals over the rectangle -/

theorem integral_snd {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c ^ 2 + s ^ 2 = 1)
    (z : ℝ × ℝ) (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, |g y| ≤ C) :
    ∫ p in rect z c s a b, g p.2 = ∫ y, g y * len z c s a b y := by
  have hR := rect_measurable z c s a b
  have hfin : IsFiniteMeasure (volume.restrict (rect z c s a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_volume_ne_top hu z a b).lt_top⟩
  have hint : Integrable ((rect z c s a b).indicator fun p : ℝ × ℝ => g p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [integrable_indicator_iff hR, ← Measure.volume_eq_prod]
    exact Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC p.2)
  rw [← integral_indicator hR, Measure.volume_eq_prod, integral_prod_symm _ hint]
  congr 1
  funext y
  have e : (fun x => (rect z c s a b).indicator (fun p : ℝ × ℝ => g p.2) (x, y))
      = (Ioo (z.1 + lo s c a b (y - z.2)) (z.1 + hi s c a b (y - z.2))).indicator
          (fun _ => g y) := by
    funext x
    by_cases h : x ∈ Ioo (z.1 + lo s c a b (y - z.2)) (z.1 + hi s c a b (y - z.2))
    · rw [indicator_of_mem h, indicator_of_mem ((hsection hc hs z a b x y).2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hsection hc hs z a b x y).1 h)]
  rw [e, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
  unfold len
  rw [mul_comm, max_comm]
  congr 2
  ring

theorem int_psi (k h : ℝ) : ∫ y in Iio h, psi (y - k) = phi (h - k) / 2 := by
  have e : (Iio h).indicator (fun y => psi (y - k)) = (Ioo k h).indicator (fun y => y - k) := by
    funext y
    unfold psi
    by_cases h1 : y < h
    · rw [indicator_of_mem (show y ∈ Iio h from h1)]
      by_cases h2 : k < y
      · rw [indicator_of_mem (show y ∈ Ioo k h from ⟨h2, h1⟩), max_eq_left (by linarith)]
      · rw [indicator_of_notMem (show y ∉ Ioo k h from fun hh => h2 hh.1),
          max_eq_right (by linarith [not_lt.1 h2])]
    · rw [indicator_of_notMem (show y ∉ Iio h from h1),
        indicator_of_notMem (show y ∉ Ioo k h from fun hh => h1 hh.2)]
  rw [← integral_indicator measurableSet_Iio, e, integral_indicator measurableSet_Ioo]
  unfold phi
  rcases le_total k h with hkh | hkh
  · rw [max_eq_left (by linarith), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hkh, intervalIntegral.integral_comp_sub_right (fun y => y),
      _root_.integral_id]
    ring
  · rw [Ioo_eq_empty (not_lt.2 hkh), max_eq_right (by linarith)]
    simp

theorem psi_int_on (k h : ℝ) : IntegrableOn (fun y => psi (y - k)) (Iio h) := by
  have e : (Iio h).indicator (fun y => psi (y - k)) = (Ico k h).indicator (fun y => psi (y - k)) := by
    funext y
    by_cases h1 : y < h
    · rw [indicator_of_mem (show y ∈ Iio h from h1)]
      by_cases h2 : k ≤ y
      · rw [indicator_of_mem (show y ∈ Ico k h from ⟨h2, h1⟩)]
      · rw [indicator_of_notMem (show y ∉ Ico k h from fun hh => h2 hh.1)]
        unfold psi
        exact max_eq_right (by linarith [not_le.1 h2])
    · rw [indicator_of_notMem (show y ∉ Iio h from h1),
        indicator_of_notMem (show y ∉ Ico k h from fun hh => h1 hh.2)]
  rw [← integrable_indicator_iff measurableSet_Iio, e, integrable_indicator_iff measurableSet_Ico]
  have : Continuous fun y => psi (y - k) := by unfold psi; fun_prop
  exact (this.continuousOn.integrableOn_compact (isCompact_Icc (a := k) (b := h))).mono_set
    Ico_subset_Icc_self

/-- Area of the rectangle below height `h`. -/
noncomputable def below (z : ℝ × ℝ) (c s a b h : ℝ) : ℝ :=
  trap (2*a*s) (2*b*c) (h - (z.2 - (a * s + b * c))) / (2 * s * c)

theorem int_len {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c ^ 2 + s ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ × ℝ) (h : ℝ) :
    ∫ y in Iio h, len z c s a b y = below z c s a b h := by
  set k := z.2 - (a * s + b * c) with hk
  have e : (fun y => len z c s a b y)
      = fun y => (psi (y - k) - psi (y - (k + 2*a*s)) - psi (y - (k + 2*b*c))
          + psi (y - (k + 2*a*s + 2*b*c))) / (s * c) := by
    funext y
    rw [len_eq hc hs hu ha hb, ← hk]
    congr 1
    rw [show y - k - 2*a*s - 2*b*c = y - (k + 2*a*s + 2*b*c) by ring,
      show y - k - 2*a*s = y - (k + 2*a*s) by ring,
      show y - k - 2*b*c = y - (k + 2*b*c) by ring]
  have i1 := psi_int_on k h
  have i2 := psi_int_on (k + 2*a*s) h
  have i3 := psi_int_on (k + 2*b*c) h
  have i4 := psi_int_on (k + 2*a*s + 2*b*c) h
  have i12 : IntegrableOn (fun y => psi (y - k) - psi (y - (k + 2*a*s))) (Iio h) := i1.sub i2
  have i123 : IntegrableOn
      (fun y => psi (y - k) - psi (y - (k + 2*a*s)) - psi (y - (k + 2*b*c))) (Iio h) := i12.sub i3
  rw [e, integral_div, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
    int_psi, int_psi, int_psi, int_psi]
  unfold below trap
  rw [← hk, show h - (k + 2*a*s) = h - k - 2*a*s by ring,
    show h - (k + 2*b*c) = h - k - 2*b*c by ring,
    show h - (k + 2*a*s + 2*b*c) = h - k - 2*a*s - 2*b*c by ring]
  ring

/-- `∫` over the rectangle of the indicator of `{y < h}`. -/
theorem int_below {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c ^ 2 + s ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ × ℝ) (h : ℝ) :
    ∫ p in rect z c s a b, (Iio h).indicator (fun _ => (1:ℝ)) p.2 = below z c s a b h := by
  rw [integral_snd hc hs hu z _ (measurable_const.indicator measurableSet_Iio) 1 (fun y => by
      by_cases hy : y ∈ Iio h
      · rw [indicator_of_mem hy]; simp
      · rw [indicator_of_notMem hy]; simp), ← int_len hc hs hu ha hb,
    ← integral_indicator measurableSet_Iio]
  congr 1
  funext y
  by_cases hy : y ∈ Iio h
  · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]

theorem ico_eq (l r y : ℝ) (h : l ≤ r) : (Ico l r).indicator (fun _ => (1:ℝ)) y
    = (Iio r).indicator (fun _ => (1:ℝ)) y - (Iio l).indicator (fun _ => (1:ℝ)) y := by
  simp only [indicator_apply, mem_Ico, mem_Iio]
  by_cases h1 : y < l
  · rw [if_neg (fun hh => absurd hh.1 (not_le.2 h1)), if_pos (lt_of_lt_of_le h1 h), if_pos h1,
      sub_self]
  · rw [if_neg h1, sub_zero]
    by_cases h2 : y < r
    · rw [if_pos ⟨le_of_not_gt h1, h2⟩, if_pos h2]
    · rw [if_neg (fun hh => h2 hh.2), if_neg h2]

theorem ind_int {c s a b : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) (t : Set ℝ)
    (ht : MeasurableSet t) (v : ℝ) :
    Integrable (fun p : ℝ × ℝ => t.indicator (fun _ => v) p.2)
      (volume.restrict (rect z c s a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (rect z c s a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (rect_volume_ne_top hu z a b).lt_top⟩
  refine Integrable.of_bound ((measurable_const.indicator ht).comp measurable_snd).aestronglyMeasurable
    |v| (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : p.2 ∈ t
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, abs_zero]; exact abs_nonneg v

theorem int_ico {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c ^ 2 + s ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ × ℝ) (l r v : ℝ) (h : l ≤ r) :
    ∫ p in rect z c s a b, (Ico l r).indicator (fun _ => v) p.2
      = v * (below z c s a b r - below z c s a b l) := by
  have e : (fun p : ℝ × ℝ => (Ico l r).indicator (fun _ => v) p.2)
      = fun p => v * ((Iio r).indicator (fun _ => (1:ℝ)) p.2
          - (Iio l).indicator (fun _ => (1:ℝ)) p.2) := by
    funext p
    rw [← ico_eq l r p.2 h]
    by_cases hp : p.2 ∈ Ico l r
    · rw [indicator_of_mem hp, indicator_of_mem hp, mul_one]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero]
  rw [e, integral_const_mul,
    integral_sub (ind_int hu z _ measurableSet_Iio 1) (ind_int hu z _ measurableSet_Iio 1),
    int_below hc hs hu ha hb, int_below hc hs hu ha hb]

/-- `E` for the rectangle: the integral of `w(y)`. -/
noncomputable def Ew (z : ℝ × ℝ) (c s a b : ℝ) : ℝ :=
  26/100 * below z c s a b 1 + 24/100 * below z c s a b (3/4) - 50/100 * below z c s a b (1/4)

theorem w_int {c s a b : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ => Gen.w p.2) (volume.restrict (rect z c s a b)) :=
  ((ind_int hu z _ measurableSet_Ico _).add (ind_int hu z _ measurableSet_Ico _)).add
    (ind_int hu z _ measurableSet_Ico _)

theorem int_w {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c ^ 2 + s ^ 2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ × ℝ) :
    ∫ p in rect z c s a b, Gen.w p.2 = Ew z c s a b := by
  have i1 := ind_int (a := a) (b := b) hu z _ (measurableSet_Ico (a := (1:ℝ)/4) (b := 1/2)) (1/2)
  have i2 := ind_int (a := a) (b := b) hu z _ (measurableSet_Ico (a := (1:ℝ)/2) (b := 3/4)) (1/2)
  have i3 := ind_int (a := a) (b := b) hu z _ (measurableSet_Ico (a := (3:ℝ)/4) (b := 1)) (26/100)
  unfold Gen.w
  have i12 : Integrable (fun p : ℝ × ℝ => (Ico ((1:ℝ)/4) (1/2)).indicator (fun _ => (1:ℝ)/2) p.2
      + (Ico ((1:ℝ)/2) (3/4)).indicator (fun _ => (1:ℝ)/2) p.2)
      (volume.restrict (rect z c s a b)) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, int_ico hc hs hu ha hb z _ _ _ (by norm_num),
    int_ico hc hs hu ha hb z _ _ _ (by norm_num), int_ico hc hs hu ha hb z _ _ _ (by norm_num)]
  unfold Ew
  ring

/-! ### The same for `x` -/

theorem int_swap (z : ℝ × ℝ) (c s a b : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ p in rect z c s a b, f p = ∫ p in rect z.swap s c a b, f p.swap := by
  have mp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have emb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have e : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' rect z c s a b = rect z.swap s c a b := by
    ext p; exact swap_mem z c s a b p
  have h := mp.setIntegral_preimage_emb emb f (rect z c s a b)
  rw [e] at h
  exact h.symm

end SquareCover.Geo

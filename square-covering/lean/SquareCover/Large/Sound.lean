/-
  Soundness of the integer checker: an accepted box satisfies (S), resp. (C'), for every square
  in the box.
-/
import SquareCover.Geometry
import SquareCover.SmallTilt
import SquareCover.Large.Checker

namespace SquareCover.Large

open MeasureTheory Set SquareCover SquareCover.Geo

/-! ### Mass of a segment -/

set_option maxHeartbeats 2000000 in
theorem piece (p l h : ℝ) (hp : 0 ≤ p) (hp1 : p + 1/4 ≤ 1) :
    ∫ t in Ioo (0:ℝ) 1, (Ioo l h ∩ Ico p (p + 1/4)).indicator (fun _ => (1:ℝ)) t
      = max 0 (Small.cl (h - p) - Small.cl (l - p)) := by
  have hm : MeasurableSet (Ioo l h ∩ Ico p (p + 1/4)) := measurableSet_Ioo.inter measurableSet_Ico
  rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have e : volume.real (Ioo (0:ℝ) 1 ∩ (Ioo l h ∩ Ico p (p + 1/4)))
      = volume.real (Ioo (max l p) (min h (p + 1/4))) := by
    have e1 : (Ioo (0:ℝ) 1 ∩ (Ioo l h ∩ Ico p (p + 1/4)) : Set ℝ)
        =ᵐ[volume] (Ioo (0:ℝ) 1 ∩ (Ioo l h ∩ Ioo p (p + 1/4)) : Set ℝ) := by
      apply Filter.eventuallyEq_set.2
      filter_upwards [Measure.ae_ne volume p] with t ht
      simp only [mem_inter_iff, mem_Ico, mem_Ioo, le_iff_lt_or_eq, Ne.symm ht, or_false]
    have e2 : Ioo (0:ℝ) 1 ∩ (Ioo l h ∩ Ioo p (p + 1/4)) = Ioo (max l p) (min h (p + 1/4)) := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨h1, h2⟩, h3, h4⟩
    rw [measureReal_congr e1, e2]
  rw [e, Real.volume_real_Ioo]
  have M : ∀ x y : ℝ, (x ≤ y ∧ max x y = y ∧ min x y = x) ∨ (y ≤ x ∧ max x y = x ∧ min x y = y) :=
    fun x y => by
      rcases le_total x y with h | h
      · exact Or.inl ⟨h, max_eq_right h, min_eq_left h⟩
      · exact Or.inr ⟨h, max_eq_left h, min_eq_right h⟩
  rcases Small.cl_cases (h - p) with ⟨a1, e1⟩ | ⟨a1, a1', e1⟩ | ⟨a1, e1⟩ <;>
    rcases Small.cl_cases (l - p) with ⟨a2, e2⟩ | ⟨a2, a2', e2⟩ | ⟨a2, e2⟩ <;>
    rw [e1, e2] <;>
    rcases M l p with ⟨b1, f1, _⟩ | ⟨b1, f1, _⟩ <;>
    rcases M h (p + 1/4) with ⟨b2, _, f2⟩ | ⟨b2, _, f2⟩ <;>
    rw [f1, f2] <;>
    (rcases M (h - l) 0 with ⟨b3, f3, _⟩ | ⟨b3, f3, _⟩ <;>
      simp only [max_def] <;> split_ifs <;> linarith)

/-- `λ` or `λᶜ` on a segment, according to the first coefficient. -/
noncomputable def gen (k t : ℝ) : ℝ :=
  (Iio (1/4)).indicator (fun _ => k) t + (Ico (1/4) (1/2)).indicator (fun _ => 45/100) t
    + (Ico (1/2) (3/4)).indicator (fun _ => 28/100) t

noncomputable def Cum (k x : ℝ) : ℝ := k * Small.cl x + 45/100 * Small.cl (x - 1/4) + 28/100 * Small.cl (x - 1/2)

theorem Cum_mono {k : ℝ} (hk : 0 ≤ k) : Monotone (Cum k) := by
  intro x y h
  unfold Cum
  have h1 := mul_le_mul_of_nonneg_left (Small.cl_mono h) hk
  have h2 := Small.cl_mono (show x - 1/4 ≤ y - 1/4 by linarith)
  have h3 := Small.cl_mono (show x - 1/2 ≤ y - 1/2 by linarith)
  linarith

theorem gen_int (k l h : ℝ) (hk : 0 ≤ k) :
    ∫ t in Ioo (0:ℝ) 1, (Ioo l h).indicator (gen k) t = max 0 (Cum k h - Cum k l) := by
  have e : EqOn ((Ioo l h).indicator (gen k))
      (fun t => k * (Ioo l h ∩ Ico 0 (0 + 1/4)).indicator (fun _ => (1:ℝ)) t
        + 45/100 * (Ioo l h ∩ Ico (1/4) (1/4 + 1/4)).indicator (fun _ => (1:ℝ)) t
        + 28/100 * (Ioo l h ∩ Ico (1/2) (1/2 + 1/4)).indicator (fun _ => (1:ℝ)) t) (Ioo 0 1) := by
    intro t ht
    have h14 : (1:ℝ)/4 + 1/4 = 1/2 := by norm_num
    have h12 : (1:ℝ)/2 + 1/4 = 3/4 := by norm_num
    have h0 : (0:ℝ) + 1/4 = 1/4 := by norm_num
    have m0 : t ∈ Ico (0:ℝ) (1/4) ↔ t ∈ Iio (1/4) :=
      ⟨fun hh => hh.2, fun hh => ⟨ht.1.le, hh⟩⟩
    simp only [h14, h12, h0]
    by_cases hm : t ∈ Ioo l h
    · rw [indicator_of_mem hm]
      unfold gen
      simp only [indicator_apply, mem_inter_iff, hm, true_and, m0]
      split_ifs <;> ring
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun hh => hm (mem_of_mem_inter_left hh)),
        indicator_of_notMem (fun hh => hm (mem_of_mem_inter_left hh)), indicator_of_notMem (fun hh => hm (mem_of_mem_inter_left hh))]
      ring
  have hi : ∀ p : ℝ, Integrable (fun t => (Ioo l h ∩ Ico p (p + 1/4)).indicator (fun _ => (1:ℝ)) t)
      (volume.restrict (Ioo (0:ℝ) 1)) := fun p =>
    (integrableOn_const (by simp)).indicator (measurableSet_Ioo.inter measurableSet_Ico)
  have i0 := (hi 0).const_mul k
  have i1 := (hi (1/4)).const_mul (45/100)
  have i2 := (hi (1/2)).const_mul (28/100)
  have i01 := i0.add i1
  rw [setIntegral_congr_fun measurableSet_Ioo e]
  rw [integral_add (by exact i01) i2, integral_add i0 i1, integral_const_mul, integral_const_mul,
    integral_const_mul, piece 0 l h le_rfl (by norm_num), piece (1/4) l h (by norm_num) (by norm_num),
    piece (1/2) l h (by norm_num) (by norm_num), sub_zero, sub_zero]
  rcases le_total l h with hlh | hlh
  · have h1 := Small.cl_mono hlh
    have h2 := Small.cl_mono (show l - 1/4 ≤ h - 1/4 by linarith)
    have h3 := Small.cl_mono (show l - 1/2 ≤ h - 1/2 by linarith)
    rw [max_eq_right (sub_nonneg.2 h1), max_eq_right (sub_nonneg.2 h2),
      max_eq_right (sub_nonneg.2 h3), max_eq_right (sub_nonneg.2 (Cum_mono hk hlh))]
    unfold Cum; ring
  · have h1 := Small.cl_mono hlh
    have h2 := Small.cl_mono (show h - 1/4 ≤ l - 1/4 by linarith)
    have h3 := Small.cl_mono (show h - 1/2 ≤ l - 1/2 by linarith)
    rw [max_eq_left (sub_nonpos.2 h1), max_eq_left (sub_nonpos.2 h2),
      max_eq_left (sub_nonpos.2 h3), max_eq_left (sub_nonpos.2 (Cum_mono hk hlh))]
    ring

theorem lam_gen : Gen.lam = gen (53/100) := rfl
theorem lamc_gen : Gen.lamc = gen (41/100) := rfl

/-- The density used on line number `j` in a marked family, and its cumulative function. -/
noncomputable def kof (first : Bool) : ℝ := cond first (41/100) (53/100)

theorem kof_nn (first : Bool) : 0 ≤ kof first := by cases first <;> norm_num [kof]

noncomputable def dof (first : Bool) : ℝ → ℝ := gen (kof first)

theorem dof_nn (first : Bool) (t : ℝ) : 0 ≤ dof first t := by
  have := kof_nn first
  unfold dof gen
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> refine indicator_nonneg (fun _ _ => ?_) _ <;>
    first | exact this | norm_num

theorem S_vert {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (first : Bool) (z : ℝ × ℝ) (a b j : ℝ) :
    Gen.S (dof first) (fun t => (j, t)) (rect z c s a b)
      = max 0 (Cum (kof first) (z.2 + Geo.hi c s a b (j - z.1))
          - Cum (kof first) (z.2 + Geo.lo c s a b (j - z.1))) := by
  have e : (fun t => (j, t)) ⁻¹' rect z c s a b
      = Ioo (z.2 + Geo.lo c s a b (j - z.1)) (z.2 + Geo.hi c s a b (j - z.1)) := by
    ext t; exact vsection hc hs z a b j t
  unfold Gen.S
  rw [e]
  exact gen_int _ _ _ (kof_nn first)

theorem S_horiz {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (first : Bool) (z : ℝ × ℝ) (a b i : ℝ) :
    Gen.S (dof first) (fun t => (t, i)) (rect z c s a b)
      = Gen.S (dof first) (fun t => (i, t)) (rect z.swap s c a b) := by
  have e : (fun t => (t, i)) ⁻¹' rect z c s a b = (fun t => (i, t)) ⁻¹' rect z.swap s c a b := by
    ext t; exact swap_mem z c s a b (i, t)
  unfold Gen.S
  rw [e]

theorem S_horiz_sq (z : ℝ × ℝ) (c s a b : ℝ) (d : ℝ → ℝ) (i : ℝ) :
    Gen.S d (fun t => (t, i)) (rect z c s a b) = Gen.S d (fun t => (i, t)) (rect z.swap s c a b) := by
  have e : (fun t => (t, i)) ⁻¹' rect z c s a b = (fun t => (i, t)) ⁻¹' rect z.swap s c a b := by
    ext t; exact swap_mem z c s a b (i, t)
  unfold Gen.S
  rw [e]

/-! ### The sandwich -/

theorem abs_frac (d k P δ : ℝ) (hd : |d| ≤ δ) (hk : |k| ≤ P) (hP : 0 < P) :
    |2 * d * k / P| ≤ 2 * δ := by
  rw [abs_div, abs_of_pos hP, div_le_iff₀ hP, abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)]
  have := mul_le_mul hd hk (abs_nonneg _) (le_trans (abs_nonneg _) hd)
  linarith

noncomputable def cof (τ : ℝ) : ℝ := (1 - τ^2) / (1 + τ^2)
noncomputable def sof (τ : ℝ) : ℝ := 2 * τ / (1 + τ^2)

theorem unit_of (τ : ℝ) : cof τ ^ 2 + sof τ ^ 2 = 1 := by
  have : (1:ℝ) + τ^2 ≠ 0 := by positivity
  unfold cof sof; field_simp; ring

theorem rot_bounds (τ τ0 δ : ℝ) (h0 : 0 ≤ τ) (h0' : 0 ≤ τ0) (hd : |τ - τ0| ≤ δ) :
    |cof τ - cof τ0| ≤ 2 * δ ∧ |sof τ - sof τ0| ≤ 2 * δ
      ∧ |sof τ * cof τ0 - cof τ * sof τ0| ≤ 2 * δ := by
  have a : (1:ℝ) + τ^2 ≠ 0 := by positivity
  have b : (1:ℝ) + τ0^2 ≠ 0 := by positivity
  set P := (1 + τ^2) * (1 + τ0^2) with hP
  have hP0 : 0 < P := by positivity
  have h1 := sq_nonneg (τ - 1)
  have h2 := sq_nonneg (τ0 - 1)
  have h3 := sq_nonneg (τ - τ0)
  have h4 := mul_nonneg h0 h0'
  have h5 := mul_nonneg (sq_nonneg τ) (sq_nonneg τ0)
  have e1 : cof τ - cof τ0 = 2 * (τ0 - τ) * (τ0 + τ) / P := by
    rw [hP]; unfold cof; field_simp; ring
  have e2 : sof τ - sof τ0 = 2 * (τ - τ0) * (1 - τ * τ0) / P := by
    rw [hP]; unfold sof; field_simp; ring
  have e3 : sof τ * cof τ0 - cof τ * sof τ0 = 2 * (τ - τ0) * (1 + τ * τ0) / P := by
    rw [hP]; unfold sof cof; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    refine abs_frac _ _ _ _ (by rwa [abs_sub_comm]) ?_ hP0
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · rw [e2]
    refine abs_frac _ _ _ _ hd ?_ hP0
    rw [abs_le]; constructor <;> nlinarith
  · rw [e3]
    refine abs_frac _ _ _ _ hd ?_ hP0
    rw [abs_of_nonneg (by linarith)]
    nlinarith

theorem sandwich (z z0 : ℝ × ℝ) (c s c0 s0 δt δx δy m1 m2 : ℝ)
    (hu : c^2 + s^2 = 1) (hu0 : c0^2 + s0^2 = 1) (hc : 0 ≤ c) (hs : 0 ≤ s) (hc0 : 0 ≤ c0)
    (hs0 : 0 ≤ s0) (hδ : 0 ≤ δt) (hx : |z.1 - z0.1| ≤ δx) (hy : |z.2 - z0.2| ≤ δy)
    (hrc : |c - c0| ≤ 2 * δt) (hrs : |s - s0| ≤ 2 * δt) (hσ : |s * c0 - c * s0| ≤ 2 * δt)
    (h1 : δt + δx * c0 + δy * s0 + 2 * δt * (δx + δy) ≤ m1)
    (h2 : δt + δx * s0 + δy * c0 + 2 * δt * (δx + δy) ≤ m2) :
    rect z0 c0 s0 (1/2 - m1) (1/2 - m2) ⊆ openSq 1 z c s
      ∧ openSq 1 z c s ⊆ rect z0 c0 s0 (1/2 + m1) (1/2 + m2) := by
  have hδx : 0 ≤ δx := (abs_nonneg _).trans hx
  have hδy : 0 ≤ δy := (abs_nonneg _).trans hy
  have hk : |c * c0 + s * s0| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (c - c0), sq_nonneg (s - s0)]
  have X := abs_le.1 hx
  have Y := abs_le.1 hy
  have lin : ∀ A B α β : ℝ, |A| ≤ α → |B| ≤ β → ∀ e f : ℝ, 0 ≤ e → 0 ≤ f →
      |A * e + B * f| ≤ α * e + β * f := by
    intro A B α β hA hB e f he hf
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg he]; exact mul_le_mul_of_nonneg_right hA he
    · rw [abs_mul, abs_of_nonneg hf]; exact mul_le_mul_of_nonneg_right hB hf
  have prod : ∀ A B α : ℝ, |A| ≤ α → |B| ≤ 1 → |A * B| ≤ α := by
    intro A B α hA hB
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hB).trans hA
  have cross : ∀ A : ℝ, |A| ≤ 1/2 → |A * (s * c0 - c * s0)| ≤ δt := by
    intro A hA
    rw [abs_mul]
    exact (mul_le_mul hA hσ (abs_nonneg _) (by norm_num)).trans (by linarith)
  have hm2 : 0 ≤ m2 := le_trans (by positivity) h2
  have hm1 : 0 ≤ m1 := le_trans (by positivity) h1
  have cle : c ≤ c0 + 2 * δt := by have := (abs_le.1 hrc).2; linarith
  have sle : s ≤ s0 + 2 * δt := by have := (abs_le.1 hrs).2; linarith
  constructor
  · intro p hp
    have U : |uc z0 c0 s0 p| < 1/2 - m1 := hp.1
    have V : |vc z0 c0 s0 p| < 1/2 - m2 := hp.2
    have e1 : uc z c s p = uc z0 c0 s0 p * (c * c0 + s * s0) + vc z0 c0 s0 p * (s * c0 - c * s0)
        - ((z.1 - z0.1) * c + (z.2 - z0.2) * s) := by
      unfold uc vc; linear_combination (-((p.1 - z0.1) * c + (p.2 - z0.2) * s)) * hu0
    have e2 : vc z c s p = -(uc z0 c0 s0 p * (s * c0 - c * s0))
        + vc z0 c0 s0 p * (c * c0 + s * s0)
        - (-(z.1 - z0.1) * s + (z.2 - z0.2) * c) := by
      unfold uc vc; linear_combination (-(-(p.1 - z0.1) * s + (p.2 - z0.2) * c)) * hu0
    have d1 : |(z.1 - z0.1) * c + (z.2 - z0.2) * s| ≤ δx * c0 + δy * s0 + 2 * δt * (δx + δy) := by
      refine (lin _ _ _ _ hx hy c s hc hs).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left cle hδx, mul_le_mul_of_nonneg_left sle hδy]
    have d2 : |-(z.1 - z0.1) * s + (z.2 - z0.2) * c| ≤ δx * s0 + δy * c0 + 2 * δt * (δx + δy) := by
      refine (lin (-(z.1 - z0.1)) _ δx δy (by rwa [abs_neg]) hy s c hs hc).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left sle hδx, mul_le_mul_of_nonneg_left cle hδy]
    have U' := U.le
    have V' := V.le
    refine ⟨?_, ?_⟩
    · rw [e1]
      refine lt_of_le_of_lt (abs_sub _ _) ?_
      refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) d1) ?_
      have a1 := prod _ _ _ (le_refl |uc z0 c0 s0 p|) hk
      have a2 := cross _ (show |vc z0 c0 s0 p| ≤ 1/2 by linarith)
      linarith
    · rw [e2]
      refine lt_of_le_of_lt (abs_sub _ _) ?_
      refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) d2) ?_
      have a1 := prod _ _ _ (le_refl |vc z0 c0 s0 p|) hk
      have a2 := cross _ (show |uc z0 c0 s0 p| ≤ 1/2 by linarith)
      rw [abs_neg]
      linarith
  · intro p hp
    have U : |uc z c s p| < 1/2 := hp.1
    have V : |vc z c s p| < 1/2 := hp.2
    have e1 : uc z0 c0 s0 p = uc z c s p * (c * c0 + s * s0) - vc z c s p * (s * c0 - c * s0)
        + ((z.1 - z0.1) * c0 + (z.2 - z0.2) * s0) := by
      unfold uc vc; linear_combination (-((p.1 - z.1) * c0 + (p.2 - z.2) * s0)) * hu
    have e2 : vc z0 c0 s0 p = uc z c s p * (s * c0 - c * s0) + vc z c s p * (c * c0 + s * s0)
        + (-(z.1 - z0.1) * s0 + (z.2 - z0.2) * c0) := by
      unfold uc vc; linear_combination (-(-(p.1 - z.1) * s0 + (p.2 - z.2) * c0)) * hu
    have d1 := lin _ _ _ _ hx hy c0 s0 hc0 hs0
    have d2 := lin (-(z.1 - z0.1)) _ δx δy (by rwa [abs_neg]) hy s0 c0 hs0 hc0
    have rt : 0 ≤ 2 * δt * (δx + δy) := by positivity
    refine ⟨?_, ?_⟩
    · rw [e1]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add (abs_sub _ _) d1) ?_
      have a1 := prod _ _ _ (le_refl |uc z c s p|) hk
      have a2 := cross _ V.le
      linarith
    · rw [e2]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) d2) ?_
      have a1 := prod _ _ _ (le_refl |vc z c s p|) hk
      have a2 := cross _ U.le
      linarith

/-! ### Monotonicity -/

theorem gen_meas (k : ℝ) : Measurable (gen k) := by
  unfold gen
  exact ((measurable_const.indicator measurableSet_Iio).add
    (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.indicator measurableSet_Ico)

theorem dof_le_one (first : Bool) (t : ℝ) : |dof first t| ≤ 1 := by
  rw [abs_of_nonneg (dof_nn first t)]
  have hk : kof first ≤ 53/100 := by cases first <;> norm_num [kof]
  unfold dof gen
  simp only [indicator_apply, mem_Iio, mem_Ico]
  split_ifs <;> linarith

theorem S_mono (first : Bool) (e : ℝ → ℝ × ℝ) (he : Measurable e) (Q Q' : Set (ℝ × ℝ))
    (hQ : MeasurableSet Q) (hQ' : MeasurableSet Q') (h : Q ⊆ Q') :
    Gen.S (dof first) e Q ≤ Gen.S (dof first) e Q' := by
  have i : ∀ R : Set (ℝ × ℝ), MeasurableSet R →
      IntegrableOn ((e ⁻¹' R).indicator (dof first)) (Ioo 0 1) := by
    intro R hR
    refine Integrable.indicator ?_ (he hR)
    refine Integrable.of_bound (gen_meas _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]; exact dof_le_one first t
  exact setIntegral_mono (i Q hQ) (i Q' hQ')
    (fun t => indicator_le_indicator_of_subset (preimage_mono h) (dof_nn first) t)

/-- `1_{y<0}·v + w(y)`. -/
noncomputable def fw (v : ℝ) (p : ℝ × ℝ) : ℝ := (Iio 0).indicator (fun _ => v) p.2 + Gen.w p.2

theorem fw_nn {v : ℝ} (hv : 0 ≤ v) (p : ℝ × ℝ) : 0 ≤ fw v p :=
  add_nonneg (indicator_nonneg (fun _ _ => hv) _) (Gen.w_bounds _).1

theorem fw_int {c s : ℝ} (hu : c^2 + s^2 = 1) (z : ℝ × ℝ) (a b v : ℝ) :
    IntegrableOn (fw v) (rect z c s a b) :=
  (ind_int hu z _ measurableSet_Iio v).add (w_int hu z)

theorem fw_below {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : c^2 + s^2 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ × ℝ) (v : ℝ) :
    ∫ p in rect z c s a b, fw v p = v * below z c s a b 0 + Ew z c s a b := by
  unfold fw
  rw [integral_add (ind_int hu z _ measurableSet_Iio v) (w_int hu z), int_w hc hs hu ha hb]
  congr 1
  have e : (fun p : ℝ × ℝ => (Iio (0:ℝ)).indicator (fun _ => v) p.2)
      = fun p => v * (Iio (0:ℝ)).indicator (fun _ => (1:ℝ)) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Iio (0:ℝ)
    · rw [indicator_of_mem hp, indicator_of_mem hp, mul_one]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero]
  rw [e, integral_const_mul, int_below hc hs hu ha hb]

/-! ### Integers -/

theorem D_cast : ((D:Int):ℝ) = 4294967296 := by norm_num [D]

theorem imax_cast (a b : Int) : ((imax a b : Int) : ℝ) = max (a:ℝ) b := by
  unfold imax; split
  · rename_i h; rw [max_eq_right (by exact_mod_cast h)]
  · rename_i h; rw [max_eq_left (by exact_mod_cast (le_of_lt (not_le.1 h)))]

theorem imin_cast (a b : Int) : ((imin a b : Int) : ℝ) = min (a:ℝ) b := by
  unfold imin; split
  · rename_i h; rw [min_eq_left (by exact_mod_cast h)]
  · rename_i h; rw [min_eq_right (by exact_mod_cast (le_of_lt (not_le.1 h)))]

theorem fdiv_le (a b : Int) (hb : 0 < b) : ((fdiv a b : Int) : ℝ) ≤ (a:ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem le_cdiv (a b : Int) (hb : 0 < b) : (a:ℝ) / b ≤ ((cdiv a b : Int) : ℝ) := by
  have h : ((fdiv (-a) b : Int) : ℝ) ≤ ((-a : Int) : ℝ) / b := fdiv_le (-a) b hb
  have e : cdiv a b = -(fdiv (-a) b) := rfl
  rw [e]; push_cast at h ⊢
  rw [neg_div] at h; linarith

theorem cl_cast (x : Int) : ((cl x : Int) : ℝ) = 4294967296 * Small.cl ((x:ℝ) / 4294967296) := by
  unfold cl Small.cl
  rw [imax_cast, imin_cast, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4294967296),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4294967296)]
  norm_num [Q1]
  ring_nf

theorem dens_cast (first : Bool) (x : Int) :
    ((dens first x : Int) : ℝ) = 100 * 4294967296 * Cum (kof first) ((x:ℝ) / 4294967296) := by
  have e1 : ((x - Q1 : Int) : ℝ) / 4294967296 = (x:ℝ) / 4294967296 - 1/4 := by
    push_cast [Q1]; ring
  have e2 : ((x - Q2 : Int) : ℝ) / 4294967296 = (x:ℝ) / 4294967296 - 1/2 := by
    push_cast [Q2]; ring
  cases first <;>
  · simp only [dens, cond_true, cond_false, lam, lamc, Int.cast_add, Int.cast_mul, cl_cast, e1, e2,
      Cum, kof]
    push_cast
    ring

theorem chord_ge (first : Bool) (C S M a b d y : Int) (hC : 0 < C) (hS : 0 < S) (hM : 0 < M) :
    100 * 4294967296 * max 0
      (Cum (kof first) ((y:ℝ)/4294967296 + Geo.hi ((C:ℝ)/M) ((S:ℝ)/M) ((a:ℝ)/4294967296)
          ((b:ℝ)/4294967296) ((d:ℝ)/4294967296))
        - Cum (kof first) ((y:ℝ)/4294967296 + Geo.lo ((C:ℝ)/M) ((S:ℝ)/M) ((a:ℝ)/4294967296)
          ((b:ℝ)/4294967296) ((d:ℝ)/4294967296)))
      ≤ ((chord first C S M a b d y : Int) : ℝ) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  unfold chord
  simp only [imax_cast, Int.cast_sub, dens_cast, Int.cast_zero]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100 * 4294967296), mul_zero, mul_sub]
  refine max_le_max le_rfl (sub_le_sub ?_ ?_)
  · refine mul_le_mul_of_nonneg_left (Cum_mono (kof_nn first) ?_) (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4294967296)]
    push_cast [imin_cast]
    have u : Geo.hi ((C:ℝ)/M) ((S:ℝ)/M) ((a:ℝ)/4294967296) ((b:ℝ)/4294967296)
        ((d:ℝ)/4294967296) * 4294967296
        = min (((a * M - d * C : Int) : ℝ) / S) (((d * S + b * M : Int) : ℝ) / C) := by
      unfold Geo.hi
      rw [min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4294967296)]
      congr 1 <;> push_cast <;> field_simp
    rw [add_mul, u, div_mul_cancel₀ _ (by norm_num : (4294967296:ℝ) ≠ 0)]
    exact add_le_add le_rfl (min_le_min (le_cdiv _ _ hS) (le_cdiv _ _ hC))
  · refine mul_le_mul_of_nonneg_left (Cum_mono (kof_nn first) ?_) (by norm_num)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4294967296)]
    push_cast [imax_cast]
    have u : Geo.lo ((C:ℝ)/M) ((S:ℝ)/M) ((a:ℝ)/4294967296) ((b:ℝ)/4294967296)
        ((d:ℝ)/4294967296) * 4294967296
        = max (((-(a * M) - d * C : Int) : ℝ) / S) (((d * S - b * M : Int) : ℝ) / C) := by
      unfold Geo.lo
      rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4294967296)]
      congr 1 <;> push_cast <;> field_simp
    rw [add_mul, u, div_mul_cancel₀ _ (by norm_num : (4294967296:ℝ) ≠ 0)]
    exact add_le_add le_rfl (max_le_max (fdiv_le _ _ hS) (fdiv_le _ _ hC))

theorem Ico_step (j : ℤ) (n : ℕ) :
    Finset.Ico j (j + (n+1 : ℕ)) = insert j (Finset.Ico (j+1) (j+1 + n)) := by
  ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega

theorem lines_ge (mark : Bool) (C S M a b x y : Int) (f : ℤ → ℝ)
    (hf : ∀ i : ℤ, 100 * 4294967296 * f i
      ≤ ((chord (mark && decide (i = 0)) C S M a b (i * D - x) y : Int) : ℝ)) :
    ∀ (n : ℕ) (j : ℤ), 100 * 4294967296 * ∑ i ∈ Finset.Ico j (j + n), f i
      ≤ ((lines mark C S M a b x y n j : Int) : ℝ) := by
  intro n
  induction n with
  | zero => intro j; simp [lines]
  | succ n ih =>
    intro j
    rw [Ico_step, Finset.sum_insert (by simp), mul_add]
    simp only [lines, Int.cast_add]
    exact add_le_add (hf j) (ih (j+1))

theorem total_le (mark : Bool) (C S M a b x y : Int) (f : ℤ → ℝ) (J : Finset ℤ) (j0 j1 : ℤ)
    (h0 : ∀ i, 0 ≤ f i) (hz : ∀ i ∈ J, i < j0 ∨ j1 < i → f i = 0)
    (hf : ∀ i : ℤ, 100 * 4294967296 * f i
      ≤ ((chord (mark && decide (i = 0)) C S M a b (i * D - x) y : Int) : ℝ)) :
    100 * 4294967296 * ∑ i ∈ J, f i
      ≤ ((lines mark C S M a b x y (j1 - j0 + 1).toNat j0 : Int) : ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (lines_ge mark C S M a b x y f hf _ j0)
  set I := Finset.Ico j0 (j0 + ((j1 - j0 + 1).toNat : ℤ)) with hI
  rw [← Finset.sum_filter_of_ne (s := J) (p := fun i => i ∈ I) (fun i hi hne => ?_)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => (Finset.mem_filter.1 hi).2) (fun i _ _ => h0 i)
  · by_contra h
    refine hne (hz i hi ?_)
    rw [hI, Finset.mem_Ico] at h
    omega

theorem phi_cast (u : Int) : ((phi u : Int) : ℝ) = Geo.phi (u:ℝ) := by
  unfold phi Geo.phi
  split
  · rename_i h
    rw [max_eq_right (show (u:ℝ) ≤ 0 by exact_mod_cast h)]; simp
  · rename_i h
    rw [max_eq_left (show (0:ℝ) ≤ u by exact_mod_cast (le_of_lt (not_le.1 h)))]; push_cast; ring

theorem phi_div (x k : ℝ) (hk : 0 < k) : Geo.phi (x / k) = Geo.phi x / k^2 := by
  unfold Geo.phi
  have : max (x/k) 0 = max x 0 / k := by
    rw [← max_div_div_right hk.le, zero_div]
  rw [this, div_pow]

theorem trap_div (p q u k : ℝ) (hk : 0 < k) : trap (p/k) (q/k) (u/k) = trap p q u / k^2 := by
  unfold trap
  rw [show u/k - p/k = (u - p)/k by ring, show u/k - q/k = (u - q)/k by ring,
    show (u - p)/k - q/k = (u - p - q)/k by ring, phi_div _ _ hk, phi_div _ _ hk, phi_div _ _ hk,
    phi_div _ _ hk]
  ring

/-- The area below height `h` of the integer rectangle, exactly. -/
theorem below_cast (C S M am bm x y H : Int) (h : ℝ) (hC : 0 < C) (hS : 0 < S) (hM : 0 < M)
    (hH : (H:ℝ) = h * 4294967296 * M) :
    below ((x:ℝ)/4294967296, (y:ℝ)/4294967296) ((C:ℝ)/M) ((S:ℝ)/M) ((am:ℝ)/4294967296)
        ((bm:ℝ)/4294967296) h
      = ((area (H - (y * M - (am * S + bm * C))) (2 * am * S) (2 * bm * C) : Int) : ℝ)
          / (2 * S * C * 4294967296^2) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  set k : ℝ := 4294967296 * M with hk
  have hk0 : 0 < k := by positivity
  set low := y * M - (am * S + bm * C) with hlow
  have a1 : 2 * ((am:ℝ)/4294967296) * ((S:ℝ)/M) = ((2 * am * S : Int) : ℝ) / k := by
    rw [hk]; push_cast; field_simp
  have a2 : 2 * ((bm:ℝ)/4294967296) * ((C:ℝ)/M) = ((2 * bm * C : Int) : ℝ) / k := by
    rw [hk]; push_cast; field_simp
  have a3 : h - ((y:ℝ)/4294967296 - ((am:ℝ)/4294967296 * ((S:ℝ)/M)
      + (bm:ℝ)/4294967296 * ((C:ℝ)/M))) = ((H - low : Int) : ℝ) / k := by
    rw [hk, hlow]; push_cast; rw [hH]; field_simp
  unfold below area
  simp only []
  rw [a1, a2, a3, trap_div _ _ _ _ hk0]
  have : trap ((2 * am * S : Int) : ℝ) ((2 * bm * C : Int) : ℝ) ((H - low : Int) : ℝ)
      = ((phi (H - low) - phi (H - low - 2 * am * S) - phi (H - low - 2 * bm * C)
          + phi (H - low - 2 * am * S - 2 * bm * C) : Int) : ℝ) := by
    unfold trap
    simp only [Int.cast_add, Int.cast_sub, phi_cast]
  rw [this, hk]
  field_simp

theorem rhs_cast (C S M am bm x y ka : Int) (hC : 0 < C) (hS : 0 < S) (hM : 0 < M) :
    ((rhs ka (y * M - (am * S + bm * C)) (2 * am * S) (2 * bm * C) M : Int) : ℝ)
      = 200 * S * C * 4294967296^2
        * ((ka:ℝ)/100 * below ((x:ℝ)/4294967296, (y:ℝ)/4294967296) ((C:ℝ)/M) ((S:ℝ)/M)
              ((am:ℝ)/4294967296) ((bm:ℝ)/4294967296) 0
          + Ew ((x:ℝ)/4294967296, (y:ℝ)/4294967296) ((C:ℝ)/M) ((S:ℝ)/M)
              ((am:ℝ)/4294967296) ((bm:ℝ)/4294967296)) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  unfold Ew
  rw [below_cast C S M am bm x y 0 0 hC hS hM (by simp),
    below_cast C S M am bm x y (D * M) 1 hC hS hM (by push_cast [D]; ring),
    below_cast C S M am bm x y (Q3 * M) (3/4) hC hS hM (by push_cast [Q3]; ring),
    below_cast C S M am bm x y (Q1 * M) (1/4) hC hS hM (by push_cast [Q1]; ring)]
  unfold rhs
  simp only [zero_sub, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  field_simp
  ring

/-! ### An accepted box -/

/-- The inequality proved for one square: (S) if `kindC = false`, (C') (given (S)) otherwise. -/
def Ineq (kindC : Bool) (z : ℝ × ℝ) (c s : ℝ) : Prop :=
  cond kindC
    (Gen.LocalS → ∀ J I : Finset ℕ,
      let T1 := ∑ j ∈ J, Gen.S (if j = 0 then Gen.lamc else Gen.lam) (fun t => ((j : ℝ), t))
        (openSq 1 z c s)
      let T2 := ∑ i ∈ I, Gen.S (if i = 0 then Gen.lamc else Gen.lam) (fun t => (t, (i : ℝ)))
        (openSq 1 z c s)
      0 < T1 → 0 < T2 →
        T1 + T2 ≤ (∫ p in openSq 1 z c s, fw (1/2) p) + ∫ p in openSq 1 z c s, fw (1/2) p.swap)
    (∀ J : Finset ℤ, ∑ j ∈ J, Gen.S Gen.lam (fun t => ((j : ℝ), t)) (openSq 1 z c s)
      ≤ ∫ p in openSq 1 z c s, fw 1 p)

/-- `Ineq` for every square whose parameters lie in the box. -/
def Good (kindC : Bool) (t x y dt dx dy : Int) : Prop :=
  ∀ τ X Y : ℝ, |τ * 4294967296 - t| ≤ dt → |X * 4294967296 - x| ≤ dx →
    |Y * 4294967296 - y| ≤ dy → Ineq kindC (X, Y) (cof τ) (sof τ)

theorem dof_if (j : ℕ) : (if j = 0 then Gen.lamc else Gen.lam) = dof (decide (j = 0)) := by
  by_cases h : j = 0
  · subst h; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

theorem lam_dof : Gen.lam = dof false := rfl

theorem S_nn (first : Bool) (e : ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)) : 0 ≤ Gen.S (dof first) e Q :=
  integral_nonneg fun t => indicator_nonneg (fun t _ => dof_nn first t) t

/-- A vertical line farther from the centre than the half width of the rectangle misses it. -/
theorem S_zero {c s a b : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (first : Bool) (z : ℝ × ℝ) (j : ℝ)
    (hu : c^2 + s^2 = 1) (h : a * c + b * s ≤ |j - z.1|) :
    Gen.S (dof first) (fun t => (j, t)) (rect z c s a b) = 0 := by
  have e : (fun t => (j, t)) ⁻¹' rect z c s a b = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => ?_
    have h1 : |uc z c s (j, t)| < a := ht.1
    have h2 : |vc z c s (j, t)| < b := ht.2
    have ex : j - z.1 = uc z c s (j, t) * c - vc z c s (j, t) * s := by
      simp only [uc, vc]; linear_combination (-(j - z.1)) * hu
    have : |j - z.1| ≤ |uc z c s (j, t)| * c + |vc z c s (j, t)| * s := by
      rw [ex]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hs]
    have h3 : |uc z c s (j, t)| * c + |vc z c s (j, t)| * s < a * c + b * s := by
      rcases hc.lt_or_eq with hc' | hc'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h1 hc')
          (mul_le_mul_of_nonneg_right h2.le hs)
      · have hs' : 0 < s := by
          rcases hs.lt_or_eq with h' | h'
          · exact h'
          · rw [← hc', ← h'] at hu; norm_num at hu
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right h1.le hc)
          (mul_lt_mul_of_pos_right h2 hs')
    exact absurd (this.trans_lt h3) (not_lt.2 h)
  unfold Gen.S
  rw [e]
  simp

/-- Lines outside `[j0, j1]` carry no mass. -/
theorem S_zero_int (C S M a b x y ex j : Int) (first : Bool) (hC : 0 < C) (hS : 0 < S) (hM : 0 < M)
    (hu : ((C:ℝ)/M)^2 + ((S:ℝ)/M)^2 = 1) (hex : ex = cdiv (a * C + b * S) M)
    (hj : j < cdiv (x - ex) D ∨ fdiv (x + ex) D < j) :
    Gen.S (dof first) (fun t => ((j:ℝ), t))
      (rect ((x:ℝ)/4294967296, (y:ℝ)/4294967296) ((C:ℝ)/M) ((S:ℝ)/M) ((a:ℝ)/4294967296)
        ((b:ℝ)/4294967296)) = 0 := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  refine S_zero (by positivity) (by positivity) first _ _ hu ?_
  have hD : (0:Int) < D := by decide
  have h1 : ((a:ℝ) * C + b * S) / M ≤ (ex:ℝ) := by
    have := le_cdiv (a * C + b * S) M hM
    rw [← hex] at this; push_cast at this; exact this
  have h2 : (ex:ℝ) ≤ |(j:ℝ) * 4294967296 - x| := by
    rcases hj with hj | hj
    · have h3 : j * D < x - ex := by
        have e : cdiv (x - ex) D = -((-(x - ex)) / D) := rfl
        rw [e] at hj
        have h4 : (-(x - ex)) / D < -j := by omega
        have h5 := (Int.ediv_lt_iff_lt_mul hD).1 h4
        rw [Int.neg_mul] at h5; omega
      have h6 : (j:ℝ) * 4294967296 < x - ex := by
        have := (Int.cast_lt (R := ℝ)).2 h3
        push_cast [D_cast] at this; exact this
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have h3 : x + ex < j * D := (Int.ediv_lt_iff_lt_mul hD).1 hj
      have h6 : (x:ℝ) + ex < j * 4294967296 := by
        have := (Int.cast_lt (R := ℝ)).2 h3
        push_cast [D_cast] at this; exact this
      exact le_trans (by linarith) (le_abs_self _)
  have e1 : (a:ℝ)/4294967296 * ((C:ℝ)/M) + (b:ℝ)/4294967296 * ((S:ℝ)/M)
      = ((a:ℝ) * C + b * S) / M / 4294967296 := by field_simp
  have e2 : |(j:ℝ) - (x:ℝ)/4294967296| = |(j:ℝ) * 4294967296 - x| / 4294967296 := by
    rw [show (j:ℝ) - (x:ℝ)/4294967296 = ((j:ℝ) * 4294967296 - x) / 4294967296 by ring, abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 4294967296)]
  show _ ≤ |(j:ℝ) - (x:ℝ)/4294967296|
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (h1.trans h2) (by norm_num)

/-- The mass of the lines of a marked or unmarked family is at most the integer sum. -/
theorem mass_le (mark : Bool) (C S M a b x y ex : Int) (hC : 0 < C) (hS : 0 < S) (hM : 0 < M)
    (hu : ((C:ℝ)/M)^2 + ((S:ℝ)/M)^2 = 1) (hex : ex = cdiv (a * C + b * S) M)
    (J : Finset ℤ) (j0 : ℤ)
    (hj0 : ∀ i ∈ J, i < j0 → i < cdiv (x - ex) D) :
    100 * 4294967296 * ∑ i ∈ J, Gen.S (dof (mark && decide (i = 0))) (fun t => ((i:ℝ), t))
        (rect ((x:ℝ)/4294967296, (y:ℝ)/4294967296) ((C:ℝ)/M) ((S:ℝ)/M) ((a:ℝ)/4294967296)
          ((b:ℝ)/4294967296))
      ≤ ((lines mark C S M a b x y (fdiv (x + ex) D - j0 + 1).toNat j0 : Int) : ℝ) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  refine total_le mark C S M a b x y _ J j0 _ (fun i => S_nn _ _ _) (fun i hi h => ?_) (fun i => ?_)
  · refine S_zero_int C S M a b x y ex i _ hC hS hM hu hex ?_
    rcases h with h | h
    · exact Or.inl (hj0 i hi h)
    · exact Or.inr h
  · rw [S_vert (by positivity) (by positivity)]
    refine le_trans (le_of_eq ?_) (chord_ge _ C S M a b (i * D - x) y hC hS hM)
    have e : (i:ℝ) - (x:ℝ)/4294967296 = ((i * D - x : Int) : ℝ) / 4294967296 := by
      push_cast [D_cast]; ring
    simp only [e]

theorem ineq_of_accept (kindC : Bool) (t x y dt dx dy : Int)
    (h : accept kindC t x y dt dx dy = true) (hdt : 0 ≤ dt) (htd : dt < t) (htD : t + dt < D)
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) : Good kindC t x y dt dx dy := by
  intro τ X Y hτ hX hY
  set M := D * D + t * t with hM
  set C := D * D - t * t with hC
  set S := 2 * t * D with hS
  set rot := cdiv (2 * dt * (dx + dy)) D with hrot
  set m1 := dt + cdiv (dx * C + dy * S) M + rot with hm1
  set m2 := dt + cdiv (dx * S + dy * C) M + rot with hm2
  set a := Q2 + m1 with ha
  set b := Q2 + m2 with hb
  set am := Q2 - m1 with ham
  set bm := Q2 - m2 with hbm
  set ex := cdiv (a * C + b * S) M with hex
  set ey := cdiv (a * S + b * C) M with hey
  have ht : 0 < t := lt_of_le_of_lt hdt htd
  have htD' : t < D := by omega
  have hD : (0:Int) < D := by decide
  have iM : 0 < M := by
    have := mul_pos hD hD; have := mul_nonneg ht.le ht.le; omega
  have iC : 0 < C := by
    have : t * t < D * D := mul_lt_mul'' htD' htD' ht.le ht.le
    omega
  have iS : 0 < S := by
    have := mul_pos ht hD; rw [hS, Int.mul_assoc]; omega
  have hM' : (0:ℝ) < M := by exact_mod_cast iM
  have hC' : (0:ℝ) < C := by exact_mod_cast iC
  have hS' : (0:ℝ) < S := by exact_mod_cast iS
  set τ0 : ℝ := (t:ℝ) / 4294967296 with hτ0
  set c0 : ℝ := (C:ℝ) / M with hc0
  set s0 : ℝ := (S:ℝ) / M with hs0
  have ec : c0 = cof τ0 := by
    rw [hc0, hC, hM, cof, hτ0]; push_cast [D_cast]; field_simp
  have es : s0 = sof τ0 := by
    rw [hs0, hS, hM, sof, hτ0]; push_cast [D_cast]; field_simp
  have hu0 : c0^2 + s0^2 = 1 := by rw [ec, es]; exact unit_of _
  have hu : cof τ ^ 2 + sof τ ^ 2 = 1 := unit_of _
  -- the parameters of the square, in real units
  have D0 : (0:ℝ) < 4294967296 := by norm_num
  have scale : ∀ (v : ℝ) (n d : Int), |v * 4294967296 - n| ≤ d →
      |v - (n:ℝ)/4294967296| ≤ (d:ℝ)/4294967296 := by
    intro v n d hv
    rw [show v - (n:ℝ)/4294967296 = (v * 4294967296 - n) / 4294967296 by ring, abs_div,
      abs_of_pos D0]
    exact div_le_div_of_nonneg_right hv D0.le
  have hτ' := scale τ t dt hτ
  have hX' := scale X x dx hX
  have hY' := scale Y y dy hY
  have hτpos : 0 ≤ τ := by
    have h1 := (abs_le.1 hτ).1
    have h2 : (dt:ℝ) ≤ t := by exact_mod_cast htd.le
    nlinarith
  have hτ1 : τ ≤ 1 := by
    have h1 := (abs_le.1 hτ).2
    have h2 : (t:ℝ) + dt ≤ 4294967296 := by
      have := (Int.cast_le (R := ℝ)).2 htD.le
      push_cast [D_cast] at this; exact this
    nlinarith
  have hτ00 : 0 ≤ τ0 := by
    have : (0:ℝ) ≤ t := by exact_mod_cast ht.le
    positivity
  have hcτ : 0 ≤ cof τ := by
    unfold cof; exact div_nonneg (by nlinarith) (by positivity)
  have hsτ : 0 ≤ sof τ := by unfold sof; positivity
  obtain ⟨rc, rs, rσ⟩ := rot_bounds τ τ0 _ hτpos hτ00 hτ'
  rw [← ec] at rc rσ
  rw [← es] at rs rσ
  have hrot' : 2 * ((dt:ℝ)/4294967296) * ((dx:ℝ)/4294967296 + (dy:ℝ)/4294967296)
      ≤ (rot:ℝ)/4294967296 := by
    have := le_cdiv (2 * dt * (dx + dy)) D hD
    rw [← hrot, D_cast] at this; push_cast at this
    rw [le_div_iff₀ D0]
    refine le_trans (le_of_eq ?_) this
    field_simp
  have margin : ∀ (p q : Int), (dt:ℝ)/4294967296 + (dx:ℝ)/4294967296 * ((p:ℝ)/M)
        + (dy:ℝ)/4294967296 * ((q:ℝ)/M)
        + 2 * ((dt:ℝ)/4294967296) * ((dx:ℝ)/4294967296 + (dy:ℝ)/4294967296)
      ≤ ((dt + cdiv (dx * p + dy * q) M + rot : Int) : ℝ) / 4294967296 := by
    intro p q
    have h1 := le_cdiv (dx * p + dy * q) M iM
    push_cast at h1
    have h2 : (dx:ℝ)/4294967296 * ((p:ℝ)/M) + (dy:ℝ)/4294967296 * ((q:ℝ)/M)
        ≤ (cdiv (dx * p + dy * q) M : ℝ) / 4294967296 := by
      rw [show (dx:ℝ)/4294967296 * ((p:ℝ)/M) + (dy:ℝ)/4294967296 * ((q:ℝ)/M)
          = (((dx:ℝ) * p + dy * q) / M) / 4294967296 by field_simp]
      exact div_le_div_of_nonneg_right h1 D0.le
    push_cast
    rw [add_div, add_div]
    linarith
  have sand := sandwich (X, Y) ((x:ℝ)/4294967296, (y:ℝ)/4294967296) (cof τ) (sof τ) c0 s0
    ((dt:ℝ)/4294967296) ((dx:ℝ)/4294967296) ((dy:ℝ)/4294967296)
    ((m1:ℝ)/4294967296) ((m2:ℝ)/4294967296) hu hu0 hcτ hsτ (by positivity) (by positivity)
    (by have : (0:ℝ) ≤ dt := by exact_mod_cast hdt
        positivity) hX' hY' rc rs rσ (margin C S) (margin S C)
  have eQ2 : (Q2:ℝ) / 4294967296 = 1/2 := by norm_num [Q2]
  have ea : (a:ℝ)/4294967296 = 1/2 + (m1:ℝ)/4294967296 := by rw [ha, Int.cast_add, add_div, eQ2]
  have eb : (b:ℝ)/4294967296 = 1/2 + (m2:ℝ)/4294967296 := by rw [hb, Int.cast_add, add_div, eQ2]
  have eam : (am:ℝ)/4294967296 = 1/2 - (m1:ℝ)/4294967296 := by
    rw [ham, Int.cast_sub, sub_div, eQ2]
  have ebm : (bm:ℝ)/4294967296 = 1/2 - (m2:ℝ)/4294967296 := by
    rw [hbm, Int.cast_sub, sub_div, eQ2]
  rw [← ea, ← eb, ← eam, ← ebm] at sand
  obtain ⟨inner, outer⟩ := sand
  set Q := openSq 1 (X, Y) (cof τ) (sof τ) with hQ
  set z0 : ℝ × ℝ := ((x:ℝ)/4294967296, (y:ℝ)/4294967296) with hz0
  have mQ : MeasurableSet Q := Gen.openSq_measurable _ _ _
  -- the right-hand side, from the inner rectangle
  have below_mono : ∀ (f : ℝ × ℝ → ℝ), (∀ p, 0 ≤ f p) → IntegrableOn f Q →
      ∫ p in rect z0 c0 s0 ((am:ℝ)/4294967296) ((bm:ℝ)/4294967296), f p ≤ ∫ p in Q, f p :=
    fun f hf hi => setIntegral_mono_set hi (Filter.Eventually.of_forall hf)
      (Filter.Eventually.of_forall inner)
  have iQ : ∀ v, IntegrableOn (fw v) Q := fun v => fw_int hu _ _ _ v
  -- masses, from the outer rectangle
  have massV : ∀ (mark : Bool) (J : Finset ℤ),
      ∑ j ∈ J, Gen.S (dof (mark && decide (j = 0))) (fun t => ((j:ℝ), t)) Q
        ≤ ∑ j ∈ J, Gen.S (dof (mark && decide (j = 0))) (fun t => ((j:ℝ), t))
            (rect z0 c0 s0 ((a:ℝ)/4294967296) ((b:ℝ)/4294967296)) :=
    fun mark J => Finset.sum_le_sum fun j _ => S_mono _ _ (measurable_const.prodMk measurable_id)
      _ _ mQ (rect_measurable _ _ _ _ _) outer
  have posPQ : 0 < am → 0 < bm → 0 ≤ (am:ℝ)/4294967296 ∧ 0 ≤ (bm:ℝ)/4294967296 := by
    intro p1 p2
    have q1 : (0:ℝ) < am := by exact_mod_cast p1
    have q2 : (0:ℝ) < bm := by exact_mod_cast p2
    exact ⟨by positivity, by positivity⟩
  have K : (0:ℝ) < 200 * S * C * 4294967296^2 := by positivity
  cases kindC with
  | false =>
    show ∀ J : Finset ℤ, ∑ j ∈ J, Gen.S Gen.lam (fun t => ((j : ℝ), t)) Q ≤ ∫ p in Q, fw 1 p
    intro J
    simp only [accept, cond_false, ← hM, ← hC, ← hS, ← hrot, ← hm1, ← hm2, ← ha, ← hb, ← ham,
      ← hbm, ← hex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le] at h
    have key := mass_le false C S M a b x y ex iC iS iM hu0 hex J (cdiv (x - ex) D)
      (fun _ _ h => h)
    simp only [Bool.false_and] at key
    have mv := massV false J
    simp only [Bool.false_and] at mv
    rw [lam_dof]
    refine mv.trans ?_
    rcases h with h0 | ⟨⟨p1, p2⟩, hle⟩
    · rw [h0, Int.cast_zero] at key
      have : (0:ℝ) ≤ ∫ p in Q, fw 1 p := integral_nonneg fun p => fw_nn zero_le_one p
      linarith
    · obtain ⟨q1, q2⟩ := posPQ p1 p2
      refine le_trans ?_ (below_mono _ (fw_nn zero_le_one) (iQ 1))
      rw [fw_below (by positivity) (by positivity) hu0 q1 q2, one_mul]
      have hle' := (Int.cast_le (R := ℝ)).2 hle
      rw [rhs_cast C S M am bm x y 100 iC iS iM] at hle'
      push_cast [D_cast] at hle'
      rw [show (100:ℝ)/100 = 1 by norm_num, one_mul] at hle'
      have hle'' := mul_le_mul_of_nonneg_right key (show (0:ℝ) ≤ 2 * S * C * 4294967296 by positivity)
      refine le_of_mul_le_mul_left ?_ K
      refine le_trans (le_of_eq ?_) (hle''.trans hle')
      ring
  | true =>
    intro hLS J I T1 T2 h1 h2
    have eT1 : T1 = ∑ j ∈ J.image (fun n : ℕ => (n:ℤ)),
        Gen.S (dof (true && decide (j = 0))) (fun t => ((j:ℝ), t)) Q := by
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dof_if]; simp [hQ]
    have eT2 : T2 = ∑ i ∈ I.image (fun n : ℕ => (n:ℤ)),
        Gen.S (dof (true && decide (i = 0))) (fun t => ((i:ℝ), t))
          (openSq 1 (Y, X) (sof τ) (cof τ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dof_if, openSq_eq_rect, openSq_eq_rect,
        S_horiz_sq (X, Y) (cof τ) (sof τ) (1/2) (1/2) _ (i:ℝ)]
      simp [Prod.swap_prod_mk]
    have swapQ : ∀ f : ℝ × ℝ → ℝ,
        ∫ p in openSq 1 (Y, X) (sof τ) (cof τ), f p = ∫ p in Q, f p.swap := by
      intro f
      rw [hQ, openSq_eq_rect, openSq_eq_rect, int_swap (X, Y) (cof τ) (sof τ)]
      simp only [Prod.swap_swap, Prod.swap_prod_mk]
    have nnQ : ∀ f : ℝ × ℝ → ℝ, (∀ p, 0 ≤ f p) → 0 ≤ ∫ p in Q, f p := fun f hf =>
      integral_nonneg fun p => hf p
    simp only [accept, cond_true, ← hM, ← hC, ← hS, ← hrot, ← hm1, ← hm2, ← ha, ← hb, ← ham,
      ← hbm, ← hex, ← hey, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_le] at h
    rcases h with ⟨qx, qy⟩ | h
    · -- the square lies in the open quadrant
      have inQ : ∀ p ∈ Q, 0 < p.1 ∧ 0 < p.2 := by
        intro p hp
        have hr := outer hp
        have r1 : |uc z0 c0 s0 p| < (a:ℝ)/4294967296 := hr.1
        have r2 : |vc z0 c0 s0 p| < (b:ℝ)/4294967296 := hr.2
        have hc00 : 0 < c0 := by positivity
        have hs00 : 0 < s0 := by positivity
        have gen : ∀ (w n v : Int), ex ≤ x → True := fun _ _ _ _ => trivial
        have bound : ∀ (p' q' e n : Int), e = cdiv (a * p' + b * q') M → e ≤ n →
            (a:ℝ)/4294967296 * ((p':ℝ)/M) + (b:ℝ)/4294967296 * ((q':ℝ)/M) ≤ (n:ℝ)/4294967296 := by
          intro p' q' e n he hle
          have k1 := le_cdiv (a * p' + b * q') M iM
          rw [← he] at k1; push_cast at k1
          have k2 : (e:ℝ) ≤ n := by exact_mod_cast hle
          rw [show (a:ℝ)/4294967296 * ((p':ℝ)/M) + (b:ℝ)/4294967296 * ((q':ℝ)/M)
              = (((a:ℝ) * p' + b * q') / M) / 4294967296 by field_simp]
          exact div_le_div_of_nonneg_right (k1.trans k2) D0.le
        have bx := bound C S ex x hex qx
        have by' := bound S C ey y hey qy
        have ex1 : p.1 - z0.1 = uc z0 c0 s0 p * c0 - vc z0 c0 s0 p * s0 := by
          unfold uc vc; linear_combination (-(p.1 - z0.1)) * hu0
        have ey1 : p.2 - z0.2 = uc z0 c0 s0 p * s0 + vc z0 c0 s0 p * c0 := by
          unfold uc vc; linear_combination (-(p.2 - z0.2)) * hu0
        have u1 := abs_lt.1 r1
        have v1 := abs_lt.1 r2
        have z1 : z0.1 = (x:ℝ)/4294967296 := rfl
        have z2 : z0.2 = (y:ℝ)/4294967296 := rfl
        constructor
        · have k1 := mul_lt_mul_of_pos_right u1.1 hc00
          have k2 := mul_lt_mul_of_pos_right v1.2 hs00
          rw [← hc0, ← hs0] at bx
          linarith
        · have k1 := mul_lt_mul_of_pos_right u1.1 hs00
          have k2 := mul_lt_mul_of_pos_right v1.1 hc00
          rw [← hc0, ← hs0] at by'
          linarith
      have viaS : ∀ (z : ℝ × ℝ) (c s : ℝ), c^2 + s^2 = 1 → ∀ K : Finset ℕ,
          (∑ k ∈ K.image (fun n : ℕ => (n:ℤ)),
              Gen.S (dof (true && decide (k = 0))) (fun t => ((k:ℝ), t)) (openSq 1 z c s))
            ≤ ∫ p in openSq 1 z c s, fw 1 p := by
        intro z c s hcs K
        refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hLS z c s hcs _)
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo (fun t _ => ?_)
        · refine Integrable.indicator (Integrable.of_bound (gen_meas _).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs]; exact dof_le_one _ t))
            ((measurable_const.prodMk measurable_id) (Gen.openSq_measurable _ _ _))
        · refine Integrable.indicator (Integrable.of_bound Gen.lam_meas.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs]; exact Gen.lam_abs t))
            ((measurable_const.prodMk measurable_id) (Gen.openSq_measurable _ _ _))
        · refine indicator_le_indicator ?_
          rw [lam_dof]
          unfold dof gen kof
          cases (true && decide (k = 0)) <;>
            simp only [cond_true, cond_false, indicator_apply] <;> split_ifs <;> norm_num
      have half : ∀ p ∈ Q, fw 1 p = fw (1/2) p ∧ fw 1 p.swap = fw (1/2) p.swap := by
        intro p hp
        obtain ⟨p1, p2⟩ := inQ p hp
        have n1 : p.1 ∉ Iio (0:ℝ) := not_lt.2 p1.le
        have n2 : p.2 ∉ Iio (0:ℝ) := not_lt.2 p2.le
        unfold fw
        simp only [Prod.snd_swap, indicator_of_notMem n1, indicator_of_notMem n2, and_self]
      have k1 := viaS (X, Y) (cof τ) (sof τ) hu J
      have k2 := viaS (Y, X) (sof τ) (cof τ) (by rw [add_comm]; exact hu) I
      rw [← hQ, ← eT1] at k1
      rw [← eT2, swapQ] at k2
      rw [setIntegral_congr_fun mQ (fun p hp => (half p hp).1)] at k1
      rw [setIntegral_congr_fun mQ (fun p hp => (half p hp).2)] at k2
      exact add_le_add k1 k2
    · -- the numerical inequality
      have zero : ∀ n : Int, (n:ℝ) = 0 → ∀ T : ℝ, 0 < T → 100 * 4294967296 * T ≤ (n:ℝ) → False := by
        intro n hn T hT hle
        rw [hn] at hle
        exact absurd hle (not_le.2 (by positivity))
      have key1 := mass_le true C S M a b x y ex iC iS iM hu0 hex (J.image (fun n : ℕ => (n:ℤ)))
        (imax (cdiv (x - ex) D) 0) (fun i hi hlt => by
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hi
          unfold imax at hlt; split at hlt <;> omega)
      have le1 : 100 * 4294967296 * T1 ≤ ((lines true C S M a b x y
          (fdiv (x + ex) D - imax (cdiv (x - ex) D) 0 + 1).toNat (imax (cdiv (x - ex) D) 0) : Int) : ℝ) :=
        (mul_le_mul_of_nonneg_left (eT1 ▸ massV true _) (by norm_num)).trans key1
      -- the horizontal lines, after exchanging the coordinates
      have hu0' : s0^2 + c0^2 = 1 := by rw [add_comm]; exact hu0
      have eey : ey = cdiv (a * S + b * C) M := hey
      have key2 := mass_le true S C M a b y x ey iS iC iM hu0' eey (I.image (fun n : ℕ => (n:ℤ)))
        (imax (cdiv (y - ey) D) 0) (fun i hi hlt => by
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hi
          unfold imax at hlt; split at hlt <;> omega)
      have outer' : openSq 1 (Y, X) (sof τ) (cof τ)
          ⊆ rect (z0.swap) s0 c0 ((a:ℝ)/4294967296) ((b:ℝ)/4294967296) := by
        intro p hp
        have h' : p.swap ∈ Q := by
          rw [hQ, openSq_eq_rect, swap_mem]; exact hp
        exact (swap_mem z0 c0 s0 _ _ p).1 (outer h')
      have le2 : 100 * 4294967296 * T2 ≤ ((lines true S C M a b y x
          (fdiv (y + ey) D - imax (cdiv (y - ey) D) 0 + 1).toNat (imax (cdiv (y - ey) D) 0) : Int) : ℝ) := by
        refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans key2
        rw [eT2]
        exact Finset.sum_le_sum fun i _ => S_mono _ _ (measurable_const.prodMk measurable_id)
          _ _ (Gen.openSq_measurable _ _ _) (rect_measurable _ _ _ _ _) outer'
      rcases h with hz | hz | ⟨⟨p1, p2⟩, hle⟩
      · exact (zero _ (by rw [hz, Int.cast_zero]) T1 h1 le1).elim
      · exact (zero _ (by rw [hz, Int.cast_zero]) T2 h2 le2).elim
      · obtain ⟨q1, q2⟩ := posPQ p1 p2
        have half : (0:ℝ) ≤ 1/2 := by norm_num
        have r1 := below_mono _ (fw_nn half) (iQ (1/2))
        have r2 : ∫ p in rect z0 c0 s0 ((am:ℝ)/4294967296) ((bm:ℝ)/4294967296), fw (1/2) p.swap
            ≤ ∫ p in Q, fw (1/2) p.swap := by
          refine below_mono (fun p => fw (1/2) p.swap) (fun p => fw_nn half _) ?_
          have hfin : IsFiniteMeasure (volume.restrict Q) :=
            ⟨by rw [Measure.restrict_apply_univ, hQ, Gen.openSq_volume _ _ _ hu]; simp⟩
          refine Integrable.of_bound ?_ 2 (Filter.Eventually.of_forall fun p => ?_)
          · exact (((measurable_const.indicator measurableSet_Iio).comp measurable_snd).add
              (Gen.w_meas.comp measurable_snd)).comp measurable_swap |>.aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (fw_nn half _)]
            have w1 := (Gen.w_bounds p.swap.2).2.1
            have i1 : (Iio (0:ℝ)).indicator (fun _ => (1:ℝ)/2) p.swap.2 ≤ 1/2 :=
              indicator_apply_le' (fun _ => le_rfl) (fun _ => half)
            unfold fw; linarith
        refine le_trans ?_ (add_le_add r1 r2)
        rw [fw_below (by positivity) (by positivity) hu0 q1 q2,
          int_swap z0 c0 s0]
        simp only [Prod.swap_swap]
        rw [fw_below (by positivity) (by positivity) hu0' q1 q2]
        have hle' := (Int.cast_le (R := ℝ)).2 hle
        have e2 := rhs_cast S C M am bm y x 50 iS iC iM
        have elow : x * M - (am * C + bm * S) = x * M - (am * C + bm * S) := rfl
        rw [Int.cast_add, rhs_cast C S M am bm x y 50 iC iS iM, e2] at hle'
        push_cast [D_cast] at hle'
        rw [show (50:ℝ)/100 = 1/2 by norm_num] at hle'
        have hsum := add_le_add le1 le2
        have hle'' := mul_le_mul_of_nonneg_right hsum
          (show (0:ℝ) ≤ 2 * S * C * 4294967296 by positivity)
        refine le_of_mul_le_mul_left ?_ K
        have e1 : 200 * (S:ℝ) * C * 4294967296^2 * (T1 + T2)
            = (100 * 4294967296 * T1 + 100 * 4294967296 * T2) * (2 * S * C * 4294967296) := by ring
        rw [e1]
        simp only [← hc0, ← hs0, ← hz0] at hle'
        refine (hle''.trans hle').trans (le_of_eq ?_)
        rw [show z0.swap = ((y:ℝ)/4294967296, (x:ℝ)/4294967296) from rfl]
        ring

/-! ### Bisection -/

theorem halves (v : ℝ) (c d h : Int) (hd : 2 * h = d) (hv : |v - (c:ℝ)| ≤ (d:ℝ)) :
    |v - ((c - h : Int) : ℝ)| ≤ (h:ℝ) ∨ |v - ((c + h : Int) : ℝ)| ≤ (h:ℝ) := by
  have e : (d:ℝ) = 2 * h := by rw [← hd]; push_cast; ring
  have a := abs_le.1 hv
  rcases le_total v c with k | k
  · left; rw [abs_le]; push_cast; constructor <;> linarith
  · right; rw [abs_le]; push_cast; constructor <;> linarith

theorem good_split_t (kc : Bool) (t x y dt dx dy h : Int) (hd : 2 * h = dt)
    (h1 : Good kc (t - h) x y h dx dy) (h2 : Good kc (t + h) x y h dx dy) :
    Good kc t x y dt dx dy := by
  intro τ X Y hτ hX hY
  rcases halves _ t dt h hd hτ with k | k
  · exact h1 τ X Y k hX hY
  · exact h2 τ X Y k hX hY

theorem good_split_x (kc : Bool) (t x y dt dx dy h : Int) (hd : 2 * h = dx)
    (h1 : Good kc t (x - h) y dt h dy) (h2 : Good kc t (x + h) y dt h dy) :
    Good kc t x y dt dx dy := by
  intro τ X Y hτ hX hY
  rcases halves _ x dx h hd hX with k | k
  · exact h1 τ X Y hτ k hY
  · exact h2 τ X Y hτ k hY

theorem good_split_y (kc : Bool) (t x y dt dx dy h : Int) (hd : 2 * h = dy)
    (h1 : Good kc t x (y - h) dt dx h) (h2 : Good kc t x (y + h) dt dx h) :
    Good kc t x y dt dx dy := by
  intro τ X Y hτ hX hY
  rcases halves _ y dy h hd hY with k | k
  · exact h1 τ X Y hτ hX k
  · exact h2 τ X Y hτ hX k

theorem ver_sound (kc : Bool) : ∀ (n : ℕ) (t x y dt dx dy : Int), ver kc n t x y dt dx dy = true →
    0 ≤ dt → dt < t → t + dt < D → 0 ≤ dx → 0 ≤ dy → Good kc t x y dt dx dy := by
  intro n
  induction n with
  | zero => intro t x y dt dx dy h; simp [ver] at h
  | succ n ih =>
    intro t x y dt dx dy h hdt htd htD hdx hdy
    rw [ver, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ineq_of_accept kc t x y dt dx dy h hdt htd htD hdx hdy
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨e, a⟩, b⟩ := h
      exact good_split_t kc t x y dt dx dy _ e
        (ih _ _ _ _ _ _ a (by omega) (by omega) (by omega) hdx hdy)
        (ih _ _ _ _ _ _ b (by omega) (by omega) (by omega) hdx hdy)
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨e, a⟩, b⟩ := h
      exact good_split_x kc t x y dt dx dy _ e
        (ih _ _ _ _ _ _ a hdt htd htD (by omega) hdy)
        (ih _ _ _ _ _ _ b hdt htd htD (by omega) hdy)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨e, a⟩, b⟩ := h
      exact good_split_y kc t x y dt dx dy _ e
        (ih _ _ _ _ _ _ a hdt htd htD hdx (by omega))
        (ih _ _ _ _ _ _ b hdt htd htD hdx (by omega))

end SquareCover.Large

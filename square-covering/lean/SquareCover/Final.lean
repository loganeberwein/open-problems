/-
  (S) and (C) for every open unit square, and the unconditional theorem
  `S(k² + 1) = k` for every `k ≥ 3`.
-/
import SquareCover.Large.Tree

namespace SquareCover.Final

open MeasureTheory Set Filter SquareCover SquareCover.Geo SquareCover.Large
open scoped Topology

/-- Right side of (S). -/
noncomputable def RS (Q : Set (ℝ × ℝ)) : ℝ := ∫ p in Q, fw 1 p
/-- Right side of (C'). -/
noncomputable def RC (Q : Set (ℝ × ℝ)) : ℝ := (∫ p in Q, fw (1/2) p) + ∫ p in Q, fw (1/2) p.swap

/-- Mass on the vertical lines `x = j`. -/
noncomputable def TS (Q : Set (ℝ × ℝ)) (J : Finset ℤ) : ℝ :=
  ∑ j ∈ J, Gen.S Gen.lam (fun t => ((j : ℝ), t)) Q
noncomputable def V (Q : Set (ℝ × ℝ)) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, Gen.S (if j = 0 then Gen.lamc else Gen.lam) (fun t => ((j : ℝ), t)) Q
noncomputable def H (Q : Set (ℝ × ℝ)) (I : Finset ℕ) : ℝ :=
  ∑ i ∈ I, Gen.S (if i = 0 then Gen.lamc else Gen.lam) (fun t => (t, (i : ℝ))) Q

def PS (z : ℝ × ℝ) (c s : ℝ) : Prop := ∀ J : Finset ℤ, TS (openSq 1 z c s) J ≤ RS (openSq 1 z c s)
def PC (z : ℝ × ℝ) (c s : ℝ) : Prop := ∀ J I : Finset ℕ,
  0 < V (openSq 1 z c s) J → 0 < H (openSq 1 z c s) I →
    V (openSq 1 z c s) J + H (openSq 1 z c s) I ≤ RC (openSq 1 z c s)

/-! ### Symmetries -/

theorem rot (z : ℝ × ℝ) (c s : ℝ) : openSq 1 z s (-c) = openSq 1 z c s := by
  ext p
  have e1 : uc z s (-c) p = -vc z c s p := by simp only [uc, vc]; ring
  have e2 : vc z s (-c) p = uc z c s p := by simp only [uc, vc]; ring
  simp only [openSq, mem_setOf_eq, e1, e2, abs_neg]
  exact and_comm

theorem quad (c s : ℝ) (h : c^2 + s^2 = 1) :
    ∃ c' s', 0 < c' ∧ 0 ≤ s' ∧ c'^2 + s'^2 = 1 ∧ ∀ z, openSq 1 z c' s' = openSq 1 z c s := by
  have half : ∀ z, openSq 1 z (-c) (-s) = openSq 1 z c s := fun z =>
    (rot z s (-c)).trans (rot z c s)
  by_cases h1 : 0 < c ∧ 0 ≤ s
  · exact ⟨c, s, h1.1, h1.2, h, fun _ => rfl⟩
  by_cases h2 : 0 < s ∧ c ≤ 0
  · exact ⟨s, -c, h2.1, by linarith [h2.2], by nlinarith, fun z => rot z c s⟩
  by_cases h3 : c < 0 ∧ s ≤ 0
  · exact ⟨-c, -s, by linarith [h3.1], by linarith [h3.2], by nlinarith, half⟩
  have h4 : s < 0 ∧ 0 ≤ c := by
    rcases lt_trichotomy s 0 with hs | hs | hs
    · refine ⟨hs, ?_⟩
      by_contra hc
      exact h3 ⟨not_le.1 hc, hs.le⟩
    · exfalso
      rcases lt_trichotomy c 0 with hc | hc | hc
      · exact h3 ⟨hc, hs.le⟩
      · rw [hc, hs] at h; norm_num at h
      · exact h1 ⟨hc, hs.ge⟩
    · exfalso
      rcases le_or_gt c 0 with hc | hc
      · exact h2 ⟨hs, hc⟩
      · exact h1 ⟨hc, hs.le⟩
  refine ⟨-s, c, by linarith [h4.1], h4.2, by nlinarith, fun z => ?_⟩
  rw [← rot z (-s) c, neg_neg]

/-- The width of a unit square in either coordinate is less than `3/2`. -/
theorem near {c s : ℝ} (h : c^2 + s^2 = 1) (z p : ℝ × ℝ) (hp : p ∈ openSq 1 z c s) :
    |p.1 - z.1| < 3/4 ∧ |p.2 - z.2| < 3/4 := by
  have h1 := abs_lt.1 hp.1
  have h2 := abs_lt.1 hp.2
  have e : (uc z c s p)^2 + (vc z c s p)^2 = (p.1 - z.1)^2 + (p.2 - z.2)^2 := by
    simp only [uc, vc]; linear_combination ((p.1 - z.1)^2 + (p.2 - z.2)^2) * h
  have U : (uc z c s p)^2 < 1/4 := by nlinarith
  have V' : (vc z c s p)^2 < 1/4 := by nlinarith
  constructor <;> refine abs_lt_of_sq_lt_sq ?_ (by norm_num) <;>
    nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]

theorem S_empty (d e : ℝ → ℝ) (e' : ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ))
    (h : ∀ t ∈ Ioo (0:ℝ) 1, e' t ∈ Q → d t = 0) : Gen.S d e' Q = 0 := by
  unfold Gen.S
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  by_cases hm : t ∈ e' ⁻¹' Q
  · rw [indicator_of_mem hm]; exact h t ht hm
  · rw [indicator_of_notMem hm]

theorem RS_nn (Q : Set (ℝ × ℝ)) : 0 ≤ RS Q := integral_nonneg fun p => fw_nn zero_le_one p

/-- Translation in `x` by an integer. -/
theorem shift (X Y : ℝ) (c s : ℝ) (n : ℤ) (h : PS (X - n, Y) c s) : PS (X, Y) c s := by
  intro J
  have mem : ∀ p : ℝ × ℝ, (p.1 + -(n:ℝ), p.2) ∈ openSq 1 (X - n, Y) c s
      ↔ p ∈ openSq 1 (X, Y) c s := by
    intro p
    have e1 : uc (X - n, Y) c s (p.1 + -(n:ℝ), p.2) = uc (X, Y) c s p := by
      simp only [uc]; ring
    have e2 : vc (X - n, Y) c s (p.1 + -(n:ℝ), p.2) = vc (X, Y) c s p := by
      simp only [vc]; ring
    simp only [openSq, mem_setOf_eq, e1, e2]
  have eT : TS (openSq 1 (X, Y) c s) J
      = TS (openSq 1 (X - n, Y) c s) (J.image (fun j => j - n)) := by
    unfold TS
    rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun t => ((j:ℝ), t)) ⁻¹' openSq 1 (X, Y) c s
        = (fun t => (((j - n : ℤ) : ℝ), t)) ⁻¹' openSq 1 (X - n, Y) c s := by
      ext t
      have := mem ((j:ℝ), t)
      simp only [← sub_eq_add_neg] at this
      simp only [mem_preimage, Int.cast_sub]
      exact this.symm
    unfold Gen.S
    rw [e]
  have eR : RS (openSq 1 (X, Y) c s) = RS (openSq 1 (X - n, Y) c s) := by
    have mp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + -(n:ℝ), p.2)) :=
      (measurePreserving_add_right (volume : Measure ℝ) (-(n:ℝ))).prod (MeasurePreserving.id volume)
    have emb : MeasurableEmbedding (fun p : ℝ × ℝ => (p.1 + -(n:ℝ), p.2)) :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.addRight (-(n:ℝ)))
        (MeasurableEquiv.refl ℝ)).measurableEmbedding
    have pre : (fun p : ℝ × ℝ => (p.1 + -(n:ℝ), p.2)) ⁻¹' openSq 1 (X - n, Y) c s
        = openSq 1 (X, Y) c s := by ext p; exact mem p
    have k := mp.setIntegral_preimage_emb emb (fw 1) (openSq 1 (X - n, Y) c s)
    rw [pre] at k
    unfold RS
    rw [← k]
    refine setIntegral_congr_fun (Gen.openSq_measurable _ _ _) fun p _ => ?_
    rfl
  rw [eT, eR]
  exact h _

/-- Reflection `x ↦ -x`, which exchanges `c` and `s`. -/
theorem refl_x (X Y c s : ℝ) (h : PS (-X, Y) s c) : PS (X, Y) c s := by
  intro J
  have mem : ∀ p : ℝ × ℝ, (-p.1, p.2) ∈ openSq 1 (-X, Y) s c ↔ p ∈ openSq 1 (X, Y) c s := by
    intro p
    have e1 : uc (-X, Y) s c (-p.1, p.2) = vc (X, Y) c s p := by simp only [uc, vc]; ring
    have e2 : vc (-X, Y) s c (-p.1, p.2) = uc (X, Y) c s p := by simp only [uc, vc]; ring
    simp only [openSq, mem_setOf_eq, e1, e2]
    exact and_comm
  have eT : TS (openSq 1 (X, Y) c s) J = TS (openSq 1 (-X, Y) s c) (J.image (fun j => -j)) := by
    unfold TS
    rw [Finset.sum_image (fun a _ b _ hab => neg_injective hab)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun t => ((j:ℝ), t)) ⁻¹' openSq 1 (X, Y) c s
        = (fun t => (((-j : ℤ) : ℝ), t)) ⁻¹' openSq 1 (-X, Y) s c := by
      ext t
      simp only [mem_preimage, Int.cast_neg]
      exact (mem ((j:ℝ), t)).symm
    unfold Gen.S
    rw [e]
  have eR : RS (openSq 1 (X, Y) c s) = RS (openSq 1 (-X, Y) s c) := by
    have mp : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have emb : MeasurableEmbedding (fun p : ℝ × ℝ => (-p.1, p.2)) :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ)).measurableEmbedding
    have pre : (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' openSq 1 (-X, Y) s c = openSq 1 (X, Y) c s := by
      ext p; exact mem p
    have k := mp.setIntegral_preimage_emb emb (fw 1) (openSq 1 (-X, Y) s c)
    rw [pre] at k
    unfold RS
    rw [← k]
    rfl
  rw [eT, eR]
  exact h _

/-- Exchanging the coordinates, which exchanges `c` and `s` and the two families of lines. -/
theorem swap_sq (z : ℝ × ℝ) (c s : ℝ) (h : PC z.swap s c) : PC z c s := by
  intro J I hV hH
  have mem : ∀ p : ℝ × ℝ, p.swap ∈ openSq 1 z c s ↔ p ∈ openSq 1 z.swap s c := fun p =>
    swap_mem z c s (1/2) (1/2) p
  have eV : V (openSq 1 z c s) J = H (openSq 1 z.swap s c) J := by
    unfold V H
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (fun t => ((j:ℝ), t)) ⁻¹' openSq 1 z c s
        = (fun t => (t, (j:ℝ))) ⁻¹' openSq 1 z.swap s c := by
      ext t; exact mem (t, (j:ℝ))
    unfold Gen.S
    rw [e]
  have eH : H (openSq 1 z c s) I = V (openSq 1 z.swap s c) I := by
    unfold V H
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun t => (t, (i:ℝ))) ⁻¹' openSq 1 z c s
        = (fun t => ((i:ℝ), t)) ⁻¹' openSq 1 z.swap s c := by
      ext t; exact mem ((i:ℝ), t)
    unfold Gen.S
    rw [e]
  have eR : RC (openSq 1 z c s) = RC (openSq 1 z.swap s c) := by
    have a : ∀ f : ℝ × ℝ → ℝ,
        ∫ p in openSq 1 z c s, f p = ∫ p in openSq 1 z.swap s c, f p.swap := fun f =>
      int_swap z c s (1/2) (1/2) f
    unfold RC
    rw [a (fw (1/2)), a (fun p => fw (1/2) p.swap), add_comm]
    simp only [Prod.swap_swap]
  rw [eV] at hV
  rw [eH] at hH
  rw [eV, eH, eR, add_comm]
  exact h I J hH hV

/-! ### The zero tilt, as a limit -/

theorem dens_bd (d : ℝ → ℝ) (hd : d = Gen.lam ∨ d = Gen.lamc) :
    Measurable d ∧ (∀ t, 0 ≤ d t) ∧ ∀ t, |d t| ≤ 1 := by
  rcases hd with rfl | rfl
  · exact ⟨Gen.lam_meas, fun t => (Gen.lam_bounds t).1.trans (Gen.lam_bounds t).2.1, Gen.lam_abs⟩
  · refine ⟨Gen.lamc_meas, fun t => (Gen.lam_bounds t).1, fun t => ?_⟩
    rw [abs_of_nonneg (Gen.lam_bounds t).1]
    exact (Gen.lam_bounds t).2.1.trans (Gen.lam_bounds t).2.2.1

theorem lim {z : ℝ × ℝ} (c s : ℕ → ℝ) (hu : ∀ n, c n ^ 2 + s n ^ 2 = 1)
    (hc : Tendsto c atTop (𝓝 1)) (hs : Tendsto s atTop (𝓝 0)) :
    let Q := openSq 1 z 1 0
    let R := fun n => Q ∩ openSq 1 z (c n) (s n)
    (∀ (d : ℝ → ℝ) (_ : d = Gen.lam ∨ d = Gen.lamc) (e : ℝ → ℝ × ℝ) (_ : Measurable e),
        Tendsto (fun n => Gen.S d e (R n)) atTop (𝓝 (Gen.S d e Q))
          ∧ ∀ n, Gen.S d e (R n) ≤ Gen.S d e (openSq 1 z (c n) (s n)))
      ∧ ∀ (f : ℝ × ℝ → ℝ) (_ : Measurable f) (_ : ∀ p, 0 ≤ f p) (B : ℝ) (_ : ∀ p, f p ≤ B),
          ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0)
            ∧ ∀ n, ∫ p in openSq 1 z (c n) (s n), f p ≤ (∫ p in Q, f p) + ε n := by
  intro Q R
  have mQ : MeasurableSet Q := Gen.openSq_measurable _ _ _
  have mQn : ∀ n, MeasurableSet (openSq 1 z (c n) (s n)) := fun n => Gen.openSq_measurable _ _ _
  have mR : ∀ n, MeasurableSet (R n) := fun n => mQ.inter (mQn n)
  have ev : ∀ p ∈ Q, ∀ᶠ n in atTop, p ∈ R n := by
    intro p hp
    have h1 : Tendsto (fun n => |uc z (c n) (s n) p|) atTop (𝓝 |uc z 1 0 p|) := by
      unfold uc
      exact ((tendsto_const_nhds.mul hc).add (tendsto_const_nhds.mul hs)).abs
    have h2 : Tendsto (fun n => |vc z (c n) (s n) p|) atTop (𝓝 |vc z 1 0 p|) := by
      unfold vc
      exact ((tendsto_const_nhds.mul hs).add (tendsto_const_nhds.mul hc)).abs
    filter_upwards [h1.eventually_lt_const hp.1, h2.eventually_lt_const hp.2] with n a b
    exact ⟨hp, a, b⟩
  have ptw : ∀ {α : Type} (e : α → ℝ × ℝ) (d : α → ℝ) (t : α),
      Tendsto (fun n => (e ⁻¹' R n).indicator d t) atTop (𝓝 ((e ⁻¹' Q).indicator d t)) := by
    intro α e d t
    by_cases h : e t ∈ Q
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev _ h] with n hn
      rw [indicator_of_mem (show t ∈ e ⁻¹' Q from h), indicator_of_mem (show t ∈ e ⁻¹' R n from hn)]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      beta_reduce
      rw [indicator_of_notMem (show t ∉ e ⁻¹' Q from h),
        indicator_of_notMem (show t ∉ e ⁻¹' R n from fun k => h k.1)]
  constructor
  · intro d hd e he
    obtain ⟨dm, d0, d1⟩ := dens_bd d hd
    have i : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
        IntegrableOn ((e ⁻¹' S).indicator d) (Ioo 0 1) := fun S hS =>
      Integrable.indicator (Integrable.of_bound dm.aestronglyMeasurable 1
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact d1 t)) (he hS)
    refine ⟨?_, fun n => ?_⟩
    · unfold Gen.S
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (i _ (mR n)).aestronglyMeasurable) (integrable_const 1)
        (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ptw e d t)
      rw [Real.norm_eq_abs]
      by_cases h : t ∈ e ⁻¹' R n
      · rw [indicator_of_mem h]; exact d1 t
      · rw [indicator_of_notMem h]; simp
    · exact setIntegral_mono (i _ (mR n)) (i _ (mQn n))
        (fun t => indicator_le_indicator_of_subset (preimage_mono inter_subset_right) d0 t)
  · intro f fm f0 B fB
    have B0 : 0 ≤ B := (f0 0).trans (fB 0)
    have vQ : volume Q = 1 := Gen.openSq_volume _ _ _ (by norm_num)
    have vQn : ∀ n, volume (openSq 1 z (c n) (s n)) = 1 := fun n => Gen.openSq_volume _ _ _ (hu n)
    have fin : ∀ n, IsFiniteMeasure (volume.restrict (openSq 1 z (c n) (s n))) := fun n =>
      ⟨by rw [Measure.restrict_apply_univ, vQn]; exact ENNReal.one_lt_top⟩
    have finQ : IsFiniteMeasure (volume.restrict Q) :=
      ⟨by rw [Measure.restrict_apply_univ, vQ]; exact ENNReal.one_lt_top⟩
    have bd : ∀ p, ‖f p‖ ≤ B := fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (f0 p)]; exact fB p
    have iQ : IntegrableOn f Q := Integrable.of_bound fm.aestronglyMeasurable B
      (Eventually.of_forall bd)
    have iQn : ∀ n, IntegrableOn f (openSq 1 z (c n) (s n)) := fun n =>
      Integrable.of_bound fm.aestronglyMeasurable B (Eventually.of_forall bd)
    have vol : Tendsto (fun n => volume.real (R n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => ∫ p in Q, (R n).indicator (fun _ => (1:ℝ)) p) atTop
          (𝓝 (∫ p in Q, Q.indicator (fun _ => (1:ℝ)) p)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => 1)
          (fun n => (measurable_const.indicator (mR n)).aestronglyMeasurable) (integrable_const 1)
          (fun n => Eventually.of_forall fun p => ?_)
          (Eventually.of_forall fun p => ptw id (fun _ => (1:ℝ)) p)
        by_cases h : p ∈ R n
        · rw [indicator_of_mem h]; simp
        · rw [indicator_of_notMem h]; simp
      have e1 : ∀ n, ∫ p in Q, (R n).indicator (fun _ => (1:ℝ)) p = volume.real (R n) := by
        intro n
        rw [setIntegral_indicator (mR n), setIntegral_const, smul_eq_mul, mul_one]
        congr 1
        exact inter_eq_right.2 inter_subset_left
      have e2 : ∫ p in Q, Q.indicator (fun _ => (1:ℝ)) p = 1 := by
        rw [setIntegral_indicator mQ, inter_self, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def, vQ, ENNReal.toReal_one]
      simpa only [e1, e2] using h1
    refine ⟨fun n => B * (1 - volume.real (R n)), ?_, fun n => ?_⟩
    · have := (tendsto_const_nhds (x := (1:ℝ))).sub vol
      simpa using (tendsto_const_nhds (x := B)).mul this
    · have split : ∫ p in openSq 1 z (c n) (s n), f p
          = (∫ p in R n, f p) + ∫ p in openSq 1 z (c n) (s n) \ Q, f p := by
        have := integral_inter_add_diff (μ := volume) (s := openSq 1 z (c n) (s n)) (t := Q)
          (f := f) mQ (iQn n)
        rw [inter_comm] at this
        exact this.symm
      have a1 : ∫ p in R n, f p ≤ ∫ p in Q, f p :=
        setIntegral_mono_set iQ (Eventually.of_forall f0)
          (Eventually.of_forall (inter_subset_left : R n ⊆ Q))
      have a2 : ∫ p in openSq 1 z (c n) (s n) \ Q, f p
          ≤ B * volume.real (openSq 1 z (c n) (s n) \ Q) := by
        have hfin : volume (openSq 1 z (c n) (s n) \ Q) < ⊤ :=
          lt_of_le_of_lt (measure_mono diff_subset) (by rw [vQn]; exact ENNReal.one_lt_top)
        refine le_trans (le_abs_self _) ?_
        rw [← Real.norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const hfin (fun p _ => bd p)
      have a3 : volume.real (openSq 1 z (c n) (s n) \ Q) = 1 - volume.real (R n) := by
        have := measureReal_inter_add_diff (μ := volume) (s := openSq 1 z (c n) (s n)) (t := Q) mQ
          (by rw [vQn]; exact ENNReal.one_ne_top)
        rw [inter_comm] at this
        have one : volume.real (openSq 1 z (c n) (s n)) = 1 := by
          rw [measureReal_def, vQn, ENNReal.toReal_one]
        rw [one] at this
        linarith
      rw [split]
      rw [a3] at a2
      exact add_le_add a1 a2

theorem fw_meas (v : ℝ) : Measurable (fw v) :=
  ((measurable_const.indicator measurableSet_Iio).comp measurable_snd).add
    (Gen.w_meas.comp measurable_snd)

theorem fw_le {v : ℝ} (hv : 0 ≤ v) (p : ℝ × ℝ) : fw v p ≤ v + 1/2 :=
  add_le_add (indicator_apply_le' (fun _ => le_rfl) (fun _ => hv)) (Gen.w_bounds _).2.1

theorem seq : ∃ c s : ℕ → ℝ, (∀ n, c n ^ 2 + s n ^ 2 = 1) ∧ Tendsto c atTop (𝓝 1)
    ∧ Tendsto s atTop (𝓝 0) ∧ ∀ n, c n = cof (1 / ((n:ℝ) + 100)) ∧ s n = sof (1 / ((n:ℝ) + 100)) := by
  refine ⟨fun n => cof (1 / ((n:ℝ) + 100)), fun n => sof (1 / ((n:ℝ) + 100)),
    fun n => unit_of _, ?_, ?_, fun n => ⟨rfl, rfl⟩⟩
  all_goals
    have t0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 100)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (n:ℝ) + 100) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa only [one_div, Pi.inv_def] using h.inv_tendsto_atTop
  · have k : ContinuousAt cof 0 := by
      unfold cof
      fun_prop (disch := norm_num)
    have := k.tendsto.comp t0
    simpa [cof, Function.comp_def] using this
  · have k : ContinuousAt sof 0 := by
      unfold sof
      fun_prop (disch := norm_num)
    have := k.tendsto.comp t0
    simpa [sof, Function.comp_def] using this

/-! ### Small tilt -/

theorem tilt {τ : ℝ} (h0 : 0 < τ) (h1 : τ * 2048 ≤ 61) : Small.Tilt (cof τ) (sof τ) := by
  have d : (0:ℝ) < 1 + τ^2 := by positivity
  refine ⟨unit_of _, by unfold sof; positivity, ?_, ?_⟩
  · unfold sof; rw [div_le_iff₀ d]; nlinarith
  · unfold cof; rw [le_div_iff₀ d]; nlinarith

theorem N_trap {c s : ℝ} (h : Small.Tilt c s) (x : ℝ) :
    Small.N c s x = trap s c x / (2 * s * c) := by
  have hs := h.s_pos
  have hsc : s ≤ c := h.s_le.trans (le_trans (by norm_num) h.c_ge)
  have hc : 0 < c := hs.trans_le hsc
  have P : ∀ y : ℝ, 0 ≤ y → Geo.phi y = y^2 := fun y hy => by unfold Geo.phi; rw [max_eq_left hy]
  have Z : ∀ y : ℝ, y ≤ 0 → Geo.phi y = 0 := fun y hy => by
    unfold Geo.phi; rw [max_eq_right hy]; ring
  have d : (0:ℝ) < 2 * s * c := by positivity
  rw [eq_div_iff d.ne']
  unfold Small.N trap
  split_ifs with a b e f
  · rw [Z x a, Z (x - s) (by linarith), Z (x - c) (by linarith), Z (x - s - c) (by linarith)]; ring
  · rw [P x (by linarith), Z (x - s) (by linarith), Z (x - c) (by linarith),
      Z (x - s - c) (by linarith)]
    field_simp; ring
  · rw [P x (by linarith), P (x - s) (by linarith), Z (x - c) (by linarith),
      Z (x - s - c) (by linarith)]
    field_simp; ring
  · rw [P x (by linarith), P (x - s) (by linarith), P (x - c) (by linarith),
      Z (x - s - c) (by linarith)]
    field_simp; ring
  · rw [P x (by linarith), P (x - s) (by linarith), P (x - c) (by linarith),
      P (x - s - c) (by linarith)]
    ring

theorem chord_eq {c s : ℝ} (h : c^2 + s^2 = 1) (hc : 0 < c) (hs : 0 < s) (X Y d : ℝ) :
    Y + Geo.lo c s (1/2) (1/2) d = (Y - (s + c)/2) + Small.lo c s (d + (c+s)/2)
      ∧ Y + Geo.hi c s (1/2) (1/2) d = (Y - (s + c)/2) + Small.hi c s (d + (c+s)/2)
      ∧ X + Geo.lo s c (1/2) (1/2) d = (X - (c + s)/2) + Small.lo c s ((c+s)/2 - d)
      ∧ X + Geo.hi s c (1/2) (1/2) d = (X - (c + s)/2) + Small.hi c s ((c+s)/2 - d) := by
  have add : ∀ (k a b p q W Z : ℝ), a + k = p → b + k = q → Z = W - k →
      W + max a b = Z + max p q ∧ W + min a b = Z + min p q := by
    intro k a b p q W Z h1 h2 h3
    subst h1 h2 h3
    rw [max_add_add_right, min_add_add_right]
    constructor <;> ring
  unfold Geo.lo Geo.hi Small.lo Small.hi Small.m
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (add ((s+c)/2) _ _ _ _ Y _ ?_ ?_ rfl).1
    · field_simp; linear_combination h
    · field_simp; linear_combination h
  · rw [min_comm (c + (d + (c+s)/2) * (s/c))]
    refine (add ((s+c)/2) _ _ _ _ Y _ ?_ ?_ rfl).2
    · field_simp; linear_combination (-1 : ℝ) * h
    · field_simp; linear_combination (-1 : ℝ) * h
  · rw [max_comm (c - ((c+s)/2 - d) * c / s)]
    refine (add ((c+s)/2) _ _ _ _ X _ ?_ ?_ rfl).1
    · field_simp; linear_combination h
    · field_simp; linear_combination h
  · refine (add ((c+s)/2) _ _ _ _ X _ ?_ ?_ rfl).2
    · field_simp; linear_combination (-1 : ℝ) * h
    · field_simp; linear_combination (-1 : ℝ) * h

theorem Cum53 : Cum (53/100) = Small.Lam := rfl

theorem Cum41 (x : ℝ) : Cum (41/100) x = Small.LamC x := by
  unfold Cum Small.LamC Small.Lam; ring

theorem vert {c s : ℝ} (h : c^2 + s^2 = 1) (hc : 0 < c) (hs : 0 < s) (X Y j : ℝ) (first : Bool) :
    Gen.S (dof first) (fun t => (j, t)) (openSq 1 (X, Y) c s)
      = Small.CM (cond first Small.LamC Small.Lam) c s (Y - (s+c)/2) (j - (X - (c+s)/2)) := by
  rw [openSq_eq_rect, S_vert hc hs]
  obtain ⟨e1, e2, _, _⟩ := chord_eq h hc hs X Y (j - X)
  have eu : j - (X - (c+s)/2) = j - X + (c+s)/2 := by ring
  unfold Small.CM
  rw [eu, ← e1, ← e2]
  cases first
  · rfl
  · simp only [kof, cond_true, Cum41]

theorem horiz {c s : ℝ} (h : c^2 + s^2 = 1) (hc : 0 < c) (hs : 0 < s) (X Y i : ℝ) (first : Bool) :
    Gen.S (dof first) (fun t => (t, i)) (openSq 1 (X, Y) c s)
      = Small.CM (cond first Small.LamC Small.Lam) c s (X - (c+s)/2) (c + s - (i - (Y - (s+c)/2))) := by
  rw [openSq_eq_rect, S_horiz_sq]
  show Gen.S (dof first) (fun t => (i, t)) (rect (Y, X) s c (1/2) (1/2)) = _
  rw [S_vert hs hc]
  obtain ⟨_, _, e3, e4⟩ := chord_eq h hc hs X Y (i - Y)
  have eu : c + s - (i - (Y - (s+c)/2)) = (c+s)/2 - (i - Y) := by ring
  unfold Small.CM
  rw [eu, ← e3, ← e4]
  cases first
  · rfl
  · simp only [kof, cond_true, Cum41]

theorem below0 {c s : ℝ} (h : Small.Tilt c s) (X Y x : ℝ) :
    below (X, Y) c s (1/2) (1/2) x = Small.N c s (x - (Y - (s+c)/2)) := by
  rw [N_trap h]
  unfold below
  have e1 : 2 * (1/2 : ℝ) * s = s := by ring
  have e2 : 2 * (1/2 : ℝ) * c = c := by ring
  have e3 : x - (Y - (1/2 * s + 1/2 * c)) = x - (Y - (s+c)/2) := by ring
  simp only [e1, e2, e3]

theorem belowx {c s : ℝ} (h : Small.Tilt c s) (X Y x : ℝ) :
    below (Y, X) s c (1/2) (1/2) x = Small.N c s (x - (X - (c+s)/2)) := by
  rw [N_trap h]
  unfold below
  have e1 : 2 * (1/2 : ℝ) * s = s := by ring
  have e2 : 2 * (1/2 : ℝ) * c = c := by ring
  have e3 : x - (X - (1/2 * c + 1/2 * s)) = x - (X - (c+s)/2) := by ring
  have sym : trap c s (x - (X - (c+s)/2)) = trap s c (x - (X - (c+s)/2)) := by
    unfold trap
    rw [show x - (X - (c+s)/2) - c - s = x - (X - (c+s)/2) - s - c by ring]; ring
  simp only [e1, e2, e3, sym]
  ring

theorem small_PS {τ : ℝ} (h0 : 0 < τ) (h1 : τ * 2048 ≤ 61) (X Y : ℝ) :
    PS (X, Y) (cof τ) (sof τ) := by
  intro J
  have T := tilt h0 h1
  have hs := T.s_pos
  have hc : 0 < cof τ := lt_of_lt_of_le (by norm_num) T.c_ge
  have hu := T.unit
  have eT : TS (openSq 1 (X, Y) (cof τ) (sof τ)) J
      = ∑ j ∈ J, Small.CM Small.Lam (cof τ) (sof τ) (Y - (sof τ + cof τ)/2)
          ((-(X - (cof τ + sof τ)/2)) + j) := by
    unfold TS
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lam_dof, vert hu hc hs X Y j false,
      show (j:ℝ) - (X - (cof τ + sof τ)/2) = -(X - (cof τ + sof τ)/2) + j by ring]
    rfl
  have eR : RS (openSq 1 (X, Y) (cof τ) (sof τ))
      = Small.Ab (cof τ) (sof τ) (Y - (sof τ + cof τ)/2)
        + Small.Eb (cof τ) (sof τ) (Y - (sof τ + cof τ)/2) := by
    unfold RS
    rw [openSq_eq_rect, fw_below hc hs hu (by norm_num) (by norm_num), one_mul]
    unfold Ew Small.Ab Small.Eb
    rw [below0 T, below0 T, below0 T, below0 T, zero_sub]
    ring
  rw [eT, eR]
  exact Small.small_S T _ _ J

/-- A square inside the open quadrant: (C') is (S) used on both families. -/
theorem quadrant {z : ℝ × ℝ} {c s : ℝ} (hu : c^2 + s^2 = 1) (hS : ∀ z c s, c^2 + s^2 = 1 → PS z c s)
    (inQ : ∀ p ∈ openSq 1 z c s, 0 < p.1 ∧ 0 < p.2) (J I : Finset ℕ) :
    V (openSq 1 z c s) J + H (openSq 1 z c s) I ≤ RC (openSq 1 z c s) := by
  have viaS : ∀ (z : ℝ × ℝ) (c s : ℝ), c^2 + s^2 = 1 → ∀ K : Finset ℕ,
      V (openSq 1 z c s) K ≤ RS (openSq 1 z c s) := by
    intro z c s h K
    refine le_trans ?_ (hS z c s h (K.image (fun n : ℕ => (n:ℤ))))
    unfold V TS
    rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 h)]
    refine Finset.sum_le_sum fun k _ => ?_
    have m : Measurable (fun t : ℝ => (((k:ℤ):ℝ), t)) := measurable_const.prodMk measurable_id
    have i : ∀ d : ℝ → ℝ, (d = Gen.lam ∨ d = Gen.lamc) →
        IntegrableOn (((fun t : ℝ => (((k:ℤ):ℝ), t)) ⁻¹' openSq 1 z c s).indicator d) (Ioo 0 1) := by
      intro d hd
      obtain ⟨dm, _, d1⟩ := dens_bd d hd
      exact Integrable.indicator (Integrable.of_bound dm.aestronglyMeasurable 1
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact d1 t))
        (m (Gen.openSq_measurable _ _ _))
    have ek : ((k:ℤ):ℝ) = (k:ℝ) := Int.cast_natCast k
    unfold Gen.S
    rw [← ek]
    refine setIntegral_mono_on (i _ ?_) (i _ (Or.inl rfl)) measurableSet_Ioo
      (fun t _ => indicator_le_indicator ?_)
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · split
      · exact (Gen.lam_bounds t).2.1
      · exact le_rfl
  have half : ∀ p ∈ openSq 1 z c s, fw 1 p = fw (1/2) p ∧ fw 1 p.swap = fw (1/2) p.swap := by
    intro p hp
    obtain ⟨p1, p2⟩ := inQ p hp
    have n1 : p.1 ∉ Iio (0:ℝ) := not_lt.2 p1.le
    have n2 : p.2 ∉ Iio (0:ℝ) := not_lt.2 p2.le
    unfold fw
    simp only [Prod.snd_swap, indicator_of_notMem n1, indicator_of_notMem n2, and_self]
  have mQ := Gen.openSq_measurable z c s
  have k1 := viaS z c s hu J
  have k2 := viaS z.swap s c (by rw [add_comm]; exact hu) I
  have e2 : V (openSq 1 z.swap s c) I = H (openSq 1 z c s) I := by
    unfold V H
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun t => ((i:ℝ), t)) ⁻¹' openSq 1 z.swap s c
        = (fun t => (t, (i:ℝ))) ⁻¹' openSq 1 z c s := by
      ext t; exact (swap_mem z c s (1/2) (1/2) ((i:ℝ), t)).symm
    unfold Gen.S
    rw [e]
  have e3 : RS (openSq 1 z.swap s c) = ∫ p in openSq 1 z c s, fw 1 p.swap := by
    unfold RS
    rw [openSq_eq_rect, openSq_eq_rect, int_swap z c s]
    simp only [Prod.swap_swap]
  rw [e2, e3, setIntegral_congr_fun mQ (fun p hp => (half p hp).2)] at k2
  unfold RS at k1
  rw [setIntegral_congr_fun mQ (fun p hp => (half p hp).1)] at k1
  exact add_le_add k1 k2

theorem small_PC (hS : ∀ z c s, c^2 + s^2 = 1 → PS z c s) {τ : ℝ} (h0 : 0 < τ)
    (h1 : τ * 2048 ≤ 61) (X Y : ℝ) : PC (X, Y) (cof τ) (sof τ) := by
  intro J I hV hH
  have T := tilt h0 h1
  have hs := T.s_pos
  have hc : 0 < cof τ := lt_of_lt_of_le (by norm_num) T.c_ge
  have hu := T.unit
  set c := cof τ with hcd
  set s := sof τ with hsd
  by_cases hmin : Y - (s + c)/2 < 0 ∨ X - (c + s)/2 < 0
  swap
  · push Not at hmin
    refine quadrant hu hS (fun p hp => ?_) J I
    have a1 := abs_lt.1 (show |uc (X, Y) c s p| < 1/2 from hp.1)
    have a2 := abs_lt.1 (show |vc (X, Y) c s p| < 1/2 from hp.2)
    have ex : p.1 - X = uc (X, Y) c s p * c - vc (X, Y) c s p * s := by
      simp only [uc, vc]; linear_combination (-(p.1 - X)) * hu
    have ey : p.2 - Y = uc (X, Y) c s p * s + vc (X, Y) c s p * c := by
      simp only [uc, vc]; linear_combination (-(p.2 - Y)) * hu
    constructor
    · have k1 := mul_lt_mul_of_pos_right a1.1 hc
      have k2 := mul_lt_mul_of_pos_right a2.2 hs
      linarith [hmin.2]
    · have k1 := mul_lt_mul_of_pos_right a1.1 hs
      have k2 := mul_lt_mul_of_pos_right a2.1 hc
      linarith [hmin.1]
  have dof_cond : ∀ (j : ℕ), cond (decide (j = 0)) Small.LamC Small.Lam
      = if j = 0 then Small.LamC else Small.Lam := fun j => by
    by_cases h : j = 0 <;> simp [h]
  have eV : V (openSq 1 (X, Y) c s) J = Small.T1 c s (Y - (s+c)/2) (X - (c+s)/2) J := by
    unfold V Small.T1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dof_if, vert hu hc hs, dof_cond]
  have eH : H (openSq 1 (X, Y) c s) I = Small.T2 c s (Y - (s+c)/2) (X - (c+s)/2) I := by
    unfold H Small.T2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dof_if, horiz hu hc hs, dof_cond]
  have eR : RC (openSq 1 (X, Y) c s)
      = (Small.Ab c s (Y - (s+c)/2) / 2 + Small.Eb c s (Y - (s+c)/2))
        + (Small.Ab c s (X - (c+s)/2) / 2 + Small.Eb c s (X - (c+s)/2)) := by
    have hu' : s^2 + c^2 = 1 := by rw [add_comm]; exact hu
    unfold RC
    rw [openSq_eq_rect, fw_below hc hs hu (by norm_num) (by norm_num),
      int_swap (X, Y) c s (1/2) (1/2) (fun p => fw (1/2) p.swap)]
    simp only [Prod.swap_swap, Prod.swap_prod_mk]
    rw [fw_below hs hc hu' (by norm_num) (by norm_num)]
    unfold Ew Small.Ab Small.Eb
    rw [below0 T, below0 T, below0 T, below0 T, belowx T, belowx T, belowx T, belowx T,
      zero_sub, zero_sub]
    ring
  rw [eV] at hV
  rw [eH] at hH
  rw [eV, eH, eR]
  exact Small.small_C T _ _ hmin J I hV hH

/-! ### Large tilt -/

theorem regionS : Range false 127926272 1780482048 0 4294967296 (-3221225472) 6442450944 :=
  Large.region_S

theorem regionC : Range true 127926272 1780482048 (-3221225472) 6442450944
    (-3221225472) 6442450944 := Large.region_C

theorem large_PS {τ : ℝ} (h0 : 61 ≤ τ * 2048) (h1 : τ * 2048 ≤ 849) (X Y : ℝ) :
    PS (X, Y) (cof τ) (sof τ) := by
  have hu := unit_of τ
  refine shift X Y _ _ ⌊X⌋ ?_
  set X' := X - ⌊X⌋ with hX'
  have x0 : 0 ≤ X' := by rw [hX']; linarith [Int.floor_le X]
  have x1 : X' ≤ 1 := by rw [hX']; linarith [Int.lt_floor_add_one X]
  intro J
  have zero : (∀ p ∈ openSq 1 (X', Y) (cof τ) (sof τ), ∀ t, p.2 = t → 0 < t → t < 3/4 → False) →
      TS (openSq 1 (X', Y) (cof τ) (sof τ)) J ≤ RS (openSq 1 (X', Y) (cof τ) (sof τ)) := by
    intro h
    have : TS (openSq 1 (X', Y) (cof τ) (sof τ)) J = 0 := by
      refine Finset.sum_eq_zero fun j _ => S_empty _ id _ _ fun t ht hm => ?_
      have h34 : 3/4 ≤ t := by
        by_contra k
        exact h _ hm t rfl ht.1 (not_le.1 k)
      exact (Gen.lam_bounds t).2.2.2 h34
    rw [this]; exact RS_nn _
  by_cases hy1 : 3/2 < Y
  · refine zero fun p hp t ht _ t34 => ?_
    have := (abs_lt.1 (near hu _ _ hp).2).1
    simp only at this; linarith
  by_cases hy0 : Y < -(3/4)
  · refine zero fun p hp t ht t0 _ => ?_
    have := (abs_lt.1 (near hu _ _ hp).2).2
    simp only at this; linarith
  have key := regionS τ X' Y (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith [not_lt.1 hy0]) (by push_cast; linarith [not_lt.1 hy1])
  exact key J

theorem large_PC (hS : Gen.LocalS) {τ : ℝ} (h0 : 61 ≤ τ * 2048) (h1 : τ * 2048 ≤ 849) (X Y : ℝ) :
    PC (X, Y) (cof τ) (sof τ) := by
  intro J I hV hH
  have hu := unit_of τ
  have pos : ∀ (d : ℕ → ℝ → ℝ) (e : ℕ → ℝ → ℝ × ℝ) (K : Finset ℕ),
      (∀ k t, 3/4 ≤ t → d k t = 0) →
      0 < ∑ k ∈ K, Gen.S (d k) (e k) (openSq 1 (X, Y) (cof τ) (sof τ)) →
      ∃ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 3/4 ∧ e k t ∈ openSq 1 (X, Y) (cof τ) (sof τ) := by
    intro d e K hd h
    by_contra hc
    push Not at hc
    refine h.ne' (Finset.sum_eq_zero fun k _ => S_empty _ id _ _ fun t ht hm => ?_)
    refine hd k t (not_lt.1 fun k' => hc k t ht.1 k' hm)
  have van : ∀ (k : ℕ) (t : ℝ), 3/4 ≤ t → (if k = 0 then Gen.lamc else Gen.lam) t = 0 := by
    intro k t ht
    have b := Gen.lam_bounds t
    split
    · exact le_antisymm (b.2.1.trans_eq (b.2.2.2 ht)) b.1
    · exact b.2.2.2 ht
  obtain ⟨j, t, t0, t1, m1⟩ := pos _ (fun j t => ((j:ℝ), t)) J van hV
  obtain ⟨i, u, u0, u1, m2⟩ := pos _ (fun i t => (t, (i:ℝ))) I van hH
  have n1 := near hu _ _ m1
  have n2 := near hu _ _ m2
  have a1 := abs_lt.1 n1.1
  have a2 := abs_lt.1 n1.2
  have a3 := abs_lt.1 n2.1
  have a4 := abs_lt.1 n2.2
  simp only at a1 a2 a3 a4
  have jn : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have inn : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have key := regionC τ X Y (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  exact key hS J I hV hH

/-! ### All squares -/

/-- A direction in the first octant is `(cof τ, sof τ)` with `τ = s / (1 + c)`. -/
theorem param {c s : ℝ} (h : c^2 + s^2 = 1) (hc : 0 < c) (hs : 0 ≤ s) (hsc : s ≤ c) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ * 2048 ≤ 849 ∧ cof τ = c ∧ sof τ = s ∧ (0 < s → 0 < τ) := by
  have d : 0 < 1 + c := by linarith
  have key : (s / (1 + c))^2 = (1 - c) / (1 + c) := by
    rw [div_pow, div_eq_div_iff (by positivity) d.ne']
    linear_combination (1 + c) * h
  have k1 : 1 + (s/(1+c))^2 = 2 / (1 + c) := by rw [key]; field_simp; ring
  have k2 : 1 - (s/(1+c))^2 = 2 * c / (1 + c) := by rw [key]; field_simp; ring
  refine ⟨s / (1 + c), div_nonneg hs d.le, ?_, ?_, ?_, fun k => div_pos k d⟩
  · have c2 : 707/1000 ≤ c := by nlinarith
    have : s / (1 + c) ≤ 849/2048 := by
      have h2 : (s/(1+c))^2 ≤ (849/2048)^2 := by
        rw [key, div_le_iff₀ d]; nlinarith
      exact (pow_le_pow_iff_left₀ (div_nonneg hs d.le) (by norm_num) two_ne_zero).1 h2
    linarith
  · unfold cof; rw [k1, k2]; field_simp
  · unfold sof; rw [k1]; field_simp

theorem all_S : ∀ z c s, c^2 + s^2 = 1 → PS z c s := by
  have oct : ∀ (X Y c s : ℝ), c^2 + s^2 = 1 → 0 < c → 0 ≤ s → s ≤ c → PS (X, Y) c s := by
    intro X Y c s h hc hs hsc
    obtain ⟨τ, t0, t1, ec, es, tp⟩ := param h hc hs hsc
    rcases hs.lt_or_eq with hs' | hs'
    · rcases le_total (τ * 2048) 61 with k | k
      · rw [← ec, ← es]; exact small_PS (tp hs') k X Y
      · rw [← ec, ← es]; exact large_PS k t1 X Y
    · have c1 : c = 1 := by
        rw [← hs'] at h
        nlinarith
      subst c1; subst hs'
      intro J
      obtain ⟨cn, sn, un, lc, ls, form⟩ := seq
      obtain ⟨hm, hf⟩ := lim (z := (X, Y)) cn sn un lc ls
      obtain ⟨ε, lε, hε⟩ := hf (fw 1) (fw_meas 1) (fw_nn zero_le_one) _ (fw_le zero_le_one)
      have l1 : Tendsto (fun n => TS (openSq 1 (X, Y) 1 0 ∩ openSq 1 (X, Y) (cn n) (sn n)) J) atTop
          (𝓝 (TS (openSq 1 (X, Y) 1 0) J)) :=
        tendsto_finsetSum _ fun j _ => (hm _ (Or.inl rfl) _
          (measurable_const.prodMk measurable_id)).1
      have l2 : Tendsto (fun n => RS (openSq 1 (X, Y) 1 0) + ε n) atTop
          (𝓝 (RS (openSq 1 (X, Y) 1 0))) := by
        simpa using (tendsto_const_nhds (x := RS (openSq 1 (X, Y) 1 0))).add lε
      refine le_of_tendsto_of_tendsto' l1 l2 fun n => ?_
      have small : PS (X, Y) (cn n) (sn n) := by
        rw [(form n).1, (form n).2]
        refine small_PS (by positivity) ?_ X Y
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      refine le_trans ?_ ((small J).trans (hε n))
      exact Finset.sum_le_sum fun j _ => (hm _ (Or.inl rfl) _
        (measurable_const.prodMk measurable_id)).2 n
  intro z c s h
  obtain ⟨c', s', hc, hs, h', e⟩ := quad c s h
  have : PS z c' s' := by
    obtain ⟨X, Y⟩ := z
    rcases le_total s' c' with k | k
    · exact oct X Y c' s' h' hc hs k
    · exact refl_x X Y c' s' (oct (-X) Y s' c' (by rw [add_comm]; exact h') (hc.trans_le k)
        hc.le k)
  unfold PS at this ⊢
  rwa [e] at this

theorem localS : Gen.LocalS := fun z c s h J => all_S z c s h J

theorem all_C : ∀ z c s, c^2 + s^2 = 1 → PC z c s := by
  have oct : ∀ (X Y c s : ℝ), c^2 + s^2 = 1 → 0 < c → 0 ≤ s → s ≤ c → PC (X, Y) c s := by
    intro X Y c s h hc hs hsc
    obtain ⟨τ, t0, t1, ec, es, tp⟩ := param h hc hs hsc
    rcases hs.lt_or_eq with hs' | hs'
    · rcases le_total (τ * 2048) 61 with k | k
      · rw [← ec, ← es]; exact small_PC all_S (tp hs') k X Y
      · rw [← ec, ← es]; exact large_PC localS k t1 X Y
    · have c1 : c = 1 := by
        rw [← hs'] at h
        nlinarith
      subst c1; subst hs'
      intro J I hV hH
      obtain ⟨cn, sn, un, lc, ls, form⟩ := seq
      obtain ⟨hm, hf⟩ := lim (z := (X, Y)) cn sn un lc ls
      have mx : Measurable (fun p : ℝ × ℝ => fw (1/2) p.swap) := (fw_meas _).comp measurable_swap
      have half : (0:ℝ) ≤ 1/2 := by norm_num
      obtain ⟨ε, lε, hε⟩ := hf (fw (1/2)) (fw_meas _) (fw_nn half) _ (fw_le half)
      obtain ⟨δ, lδ, hδ⟩ := hf (fun p => fw (1/2) p.swap) mx (fun p => fw_nn half _) _
        (fun p => fw_le half p.swap)
      set Q := openSq 1 (X, Y) 1 0 with hQ
      set R := fun n => Q ∩ openSq 1 (X, Y) (cn n) (sn n) with hR
      have dif : ∀ k : ℕ, (if k = 0 then Gen.lamc else Gen.lam) = Gen.lam
          ∨ (if k = 0 then Gen.lamc else Gen.lam) = Gen.lamc := fun k => by
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      have mv : ∀ j : ℕ, Measurable (fun t : ℝ => ((j:ℝ), t)) := fun j =>
        measurable_const.prodMk measurable_id
      have mh : ∀ i : ℕ, Measurable (fun t : ℝ => (t, (i:ℝ))) := fun i =>
        measurable_id.prodMk measurable_const
      have lV : Tendsto (fun n => V (R n) J) atTop (𝓝 (V Q J)) :=
        tendsto_finsetSum _ fun j _ => (hm _ (dif j) _ (mv j)).1
      have lH : Tendsto (fun n => H (R n) I) atTop (𝓝 (H Q I)) :=
        tendsto_finsetSum _ fun i _ => (hm _ (dif i) _ (mh i)).1
      have lR : Tendsto (fun n => RC Q + (ε n + δ n)) atTop (𝓝 (RC Q)) := by
        simpa using (tendsto_const_nhds (x := RC Q)).add (lε.add lδ)
      refine le_of_tendsto_of_tendsto (lV.add lH) lR ?_
      filter_upwards [lV.eventually_const_lt hV, lH.eventually_const_lt hH] with n a b
      have small : PC (X, Y) (cn n) (sn n) := by
        rw [(form n).1, (form n).2]
        refine small_PC all_S (by positivity) ?_ X Y
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have v1 : V (R n) J ≤ V (openSq 1 (X, Y) (cn n) (sn n)) J :=
        Finset.sum_le_sum fun j _ => (hm _ (dif j) _ (mv j)).2 n
      have h1 : H (R n) I ≤ H (openSq 1 (X, Y) (cn n) (sn n)) I :=
        Finset.sum_le_sum fun i _ => (hm _ (dif i) _ (mh i)).2 n
      have k := small J I (a.trans_le v1) (b.trans_le h1)
      have r : RC (openSq 1 (X, Y) (cn n) (sn n)) ≤ RC Q + (ε n + δ n) := by
        unfold RC
        linarith [hε n, hδ n]
      linarith
  intro z c s h
  obtain ⟨c', s', hc, hs, h', e⟩ := quad c s h
  have : PC z c' s' := by
    obtain ⟨X, Y⟩ := z
    rcases le_total s' c' with k | k
    · exact oct X Y c' s' h' hc hs k
    · exact swap_sq (X, Y) c' s' (oct Y X s' c' (by rw [add_comm]; exact h') (hc.trans_le k)
        hc.le k)
  unfold PC at this ⊢
  rwa [e] at this

/-- The right side of (C') is at most that of (C). -/
theorem split_le (p : ℝ × ℝ) : fw (1/2) p + fw (1/2) p.swap ≤ Gen.G p := by
  have w0 : ∀ x : ℝ, x < 0 → Gen.w x = 0 := fun x hx =>
    (Gen.w_bounds x).2.2.1 (by linarith)
  have w1 := fun x => (Gen.w_bounds x).2.1
  have ind : ∀ x : ℝ, (Iio (0:ℝ)).indicator (fun _ => (1:ℝ)/2) x = if x < 0 then 1/2 else 0 :=
    fun x => by simp only [indicator_apply, mem_Iio]
  unfold fw Gen.G
  simp only [Prod.snd_swap, ind]
  by_cases h1 : p.1 < 0 <;> by_cases h2 : p.2 < 0
  · rw [if_pos h1, if_pos h2, if_neg (fun h => absurd h.1 (not_le.2 h1)), w0 _ h1, w0 _ h2]
    norm_num
  · rw [if_pos h1, if_neg h2, if_neg (fun h => absurd h.1 (not_le.2 h1)), w0 _ h1]
    linarith [w1 p.2]
  · rw [if_neg h1, if_pos h2, if_neg (fun h => absurd h.2 (not_le.2 h2)), w0 _ h2]
    linarith [w1 p.1]
  · rw [if_neg h1, if_neg h2, if_pos ⟨not_lt.1 h1, not_lt.1 h2⟩]
    linarith

theorem G_meas : Measurable Gen.G := by
  unfold Gen.G
  exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd))
    ((Gen.w_meas.comp measurable_fst).add (Gen.w_meas.comp measurable_snd)) measurable_const

theorem localC : Gen.LocalC := by
  intro z c s h J I T1 T2 h1 h2
  refine (all_C z c s h J I h1 h2).trans ?_
  have fin : IsFiniteMeasure (volume.restrict (openSq 1 z c s)) :=
    ⟨by rw [Measure.restrict_apply_univ, Gen.openSq_volume _ _ _ h]; exact ENNReal.one_lt_top⟩
  have half : (0:ℝ) ≤ 1/2 := by norm_num
  have i1 : IntegrableOn (fw (1/2)) (openSq 1 z c s) :=
    Integrable.of_bound (fw_meas _).aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fw_nn half _)]; exact (fw_le half p).trans (by norm_num))
  have i2 : IntegrableOn (fun p => fw (1/2) p.swap) (openSq 1 z c s) :=
    Integrable.of_bound ((fw_meas _).comp measurable_swap).aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fw_nn half _)]
        exact (fw_le half _).trans (by norm_num))
  have i3 : IntegrableOn Gen.G (openSq 1 z c s) :=
    Integrable.of_bound G_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      have a := (Gen.w_bounds p.1)
      have b := (Gen.w_bounds p.2)
      rw [Real.norm_eq_abs, abs_le]
      unfold Gen.G
      split <;> constructor <;> linarith [a.1, a.2.1, b.1, b.2.1])
  unfold RC
  rw [← integral_add i1 i2]
  exact setIntegral_mono (i1.add i2) i3 split_le

end SquareCover.Final

namespace SquareCover

/-- **`S(k² + 1) = k` for every `k ≥ 3`**: the largest square that `k² + 1` unit squares can cover
has side `k`. -/
theorem square_cover_sq_add_one (k : ℕ) (hk : 3 ≤ k) :
    IsGreatest {L : ℝ | Covers (k * k + 1) (box L)} k :=
  Gen.S_sq_add_one k Final.localS Final.localC hk

end SquareCover

import SquareCover.Sound.Leaf3

/-! The symmetries of the line measure. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- The three symmetries of the measure used in Lemma 7. -/
structure Sym (μ : Measure (ℝ × ℝ)) (k : ℝ) : Prop where
  swap : μ.map (fun p => (p.2, p.1)) = μ
  flip : μ.map (fun p => (k - p.1, p.2)) = μ

theorem lineMeasure_apply (V : ℕ → ℕ → ℕ) (n W : ℕ) (S : Set (ℝ × ℝ)) :
    lineMeasure V n W S = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range n, ((V a b : ENNReal) / W) * (segV a b S + segH a b S) := by
  rw [lineMeasure, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [_root_.smul_apply, add_apply, smul_eq_mul]

theorem segV_apply (a b : ℕ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    segV a b S = volume ({y : ℝ | ((a : ℝ) / 4, y) ∈ S} ∩ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) := by
  rw [segV, Measure.map_apply (measV _) hS, Measure.restrict_apply (measV _ hS)]; rfl

theorem segH_apply (a b : ℕ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    segH a b S = volume ({x : ℝ | (x, (a : ℝ) / 4) ∈ S} ∩ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) := by
  rw [segH, Measure.map_apply (measH _) hS, Measure.restrict_apply (measH _ hS)]; rfl

theorem vol_reflect (K : ℝ) (A : Set ℝ) : volume ((fun x => K - x) ⁻¹' A) = volume A := by
  have h := Real.volume_preimage_mul_left (a := -1) (by norm_num) ((fun x => K + x) ⁻¹' A)
  rw [measure_preimage_add] at h
  have e : (fun x => -1 * x) ⁻¹' ((fun x => K + x) ⁻¹' A) = (fun x => K - x) ⁻¹' A := by
    ext x; simp only [mem_preimage]; rw [show K + -1 * x = K - x by ring]
  rw [← e, h]; simp

theorem lineMeasure_sym {V : ℕ → ℕ → ℕ} {n W : ℕ} (hV : TableOK V n) : Sym (lineMeasure V n W) ((n : ℝ) / 4) := by
  constructor
  · have m : Measurable fun p : ℝ × ℝ => (p.2, p.1) := measurable_swap
    ext S hS
    rw [Measure.map_apply m hS, lineMeasure_apply, lineMeasure_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [segV_apply a b hS, segH_apply a b hS, segV_apply a b (m hS), segH_apply a b (m hS), add_comm]
    rfl
  · have m : Measurable fun p : ℝ × ℝ => ((n : ℝ) / 4 - p.1, p.2) := by fun_prop
    ext S hS
    rw [Measure.map_apply m hS, lineMeasure_apply, lineMeasure_apply]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_range_reflect _ (n + 1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show n + 1 - 1 - a = n - a by omega, hV.flipLine a ha, segV_apply _ b (m hS), segV_apply _ b hS]
      congr 3
      ext y
      simp only [mem_ofPred_eq, mem_preimage]
      rw [Nat.cast_sub ha, show (n : ℝ) / 4 - ((n : ℝ) - a) / 4 = a / 4 by ring]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb := Finset.mem_range.1 hb
      rw [hV.flipPos a b hb, segH_apply _ _ (m hS), segH_apply _ b hS, ← vol_reflect ((n : ℝ) / 4)]
      congr 2
      ext x
      have e : ((n - 1 - b : ℕ) : ℝ) = n - 1 - b := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Icc, e, sub_sub_cancel]
      refine and_congr Iff.rfl ⟨fun ⟨p, q⟩ => ⟨by linarith, by linarith⟩, fun ⟨p, q⟩ => ⟨by linarith, by linarith⟩⟩

end SquareCover.Sound

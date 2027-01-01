import SquareCover.Sound.AffRun
import SquareCover.Sound.Reduce

/-! Grid measures on the whole plane, their symmetries, and the reduction of all squares to the root boxes. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Densities (times `W`) on the quarter grid of the plane: `rho a b` on the cell `(a/4,(a+1)/4) × (b/4,(b+1)/4)`,
`V a b` on piece `b` of the line `x = a/4`, `H a b` on piece `b` of the line `y = a/4`. -/
@[ext] structure PM where
  rho : ℤ → ℤ → ℕ
  V : ℤ → ℤ → ℕ
  H : ℤ → ℤ → ℕ

noncomputable def quart (b : ℤ) : Set ℝ := Ioo ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)

theorem quart_meas (b : ℤ) : MeasurableSet (quart b) := measurableSet_Ioo

/-- Length of `S` on piece `b` of the line `x = a/4`. -/
noncomputable def lv (S : Set (ℝ × ℝ)) (a b : ℤ) : ENNReal := volume ((fun y : ℝ => ((a : ℝ) / 4, y)) ⁻¹' S ∩ quart b)
noncomputable def lh (S : Set (ℝ × ℝ)) (a b : ℤ) : ENNReal := volume ((fun x : ℝ => (x, (a : ℝ) / 4)) ⁻¹' S ∩ quart b)

noncomputable def PM.measure (E : PM) (W : ℕ) : Measure (ℝ × ℝ) := Measure.sum fun p : ℤ × ℤ =>
  ((E.rho p.1 p.2 : ENNReal) / W) • volume.restrict (quart p.1 ×ˢ quart p.2)
    + ((E.V p.1 p.2 : ENNReal) / W) • Measure.map (fun y : ℝ => ((p.1 : ℝ) / 4, y)) (volume.restrict (quart p.2))
    + ((E.H p.1 p.2 : ENNReal) / W) • Measure.map (fun x : ℝ => (x, (p.1 : ℝ) / 4)) (volume.restrict (quart p.2))

theorem PM.measure_apply (E : PM) (W : ℕ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) : E.measure W S =
    ∑' p : ℤ × ℤ, ((E.rho p.1 p.2 : ENNReal) / W) * volume (S ∩ quart p.1 ×ˢ quart p.2) + ∑' p : ℤ × ℤ, ((E.V p.1 p.2 : ENNReal) / W) * lv S p.1 p.2
      + ∑' p : ℤ × ℤ, ((E.H p.1 p.2 : ENNReal) / W) * lh S p.1 p.2 := by
  rw [PM.measure, Measure.sum_apply _ hS, ← tsum_add, ← tsum_add]
  refine tsum_congr fun p => ?_
  rw [add_apply, add_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply hS, Measure.map_apply (measV _) hS, Measure.map_apply (measH _) hS, Measure.restrict_apply (measV _ hS), Measure.restrict_apply (measH _ hS)]
  rfl

theorem quart_shift (b e : ℤ) (y : ℝ) : y + (e : ℝ) / 4 ∈ quart (b + e) ↔ y ∈ quart b := by
  simp only [quart, mem_Ioo]; push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem quart_flip (K b : ℤ) (y : ℝ) : (K : ℝ) / 4 - y ∈ quart (K - 1 - b) ↔ y ∈ quart b := by
  simp only [quart, mem_Ioo]; push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Two models agree on what a square sees, after a shift by quarters. -/
theorem mass_congr {E E' : PM} {W : ℕ} {S S' : Set (ℝ × ℝ)} (d e : ℤ) (mS : MeasurableSet S) (mS' : MeasurableSet S')
    (h : ∀ x y : ℝ, (x + (d : ℝ) / 4, y + (e : ℝ) / 4) ∈ S' ↔ (x, y) ∈ S)
    (hr : ∀ a b : ℤ, ∀ x ∈ quart a, ∀ y ∈ quart b, (x, y) ∈ S → E.rho a b = E'.rho (a + d) (b + e))
    (hv : ∀ a b : ℤ, ∀ y ∈ quart b, ((a : ℝ) / 4, y) ∈ S → E.V a b = E'.V (a + d) (b + e))
    (hh : ∀ a b : ℤ, ∀ x ∈ quart b, (x, (a : ℝ) / 4) ∈ S → E.H a b = E'.H (a + e) (b + d)) :
    E.measure W S = E'.measure W S' := by
  rw [E.measure_apply W mS, E'.measure_apply W mS']
  have sh : ∀ (t : ℝ) (A : Set ℝ), volume ((fun x => x + t) ⁻¹' A) = volume A := fun t A => measure_preimage_add_right volume t A
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · rw [← ((Equiv.addRight d).prodCongr (Equiv.addRight e)).tsum_eq fun p : ℤ × ℤ => ((E'.rho p.1 p.2 : ENNReal) / W) * volume (S' ∩ quart p.1 ×ˢ quart p.2)]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    have e1 : volume (S' ∩ quart (p.1 + d) ×ˢ quart (p.2 + e)) = volume (S ∩ quart p.1 ×ˢ quart p.2) := by
      rw [← measure_preimage_add_right volume (((d : ℝ) / 4, (e : ℝ) / 4) : ℝ × ℝ) (S' ∩ _)]
      congr 1; ext q
      simp only [mem_preimage, mem_inter_iff, mem_prod, Prod.fst_add, Prod.snd_add, quart_shift]
      exact and_congr_left fun _ => h q.1 q.2
    rw [e1]
    by_cases g : (S ∩ quart p.1 ×ˢ quart p.2).Nonempty
    · obtain ⟨q, q1, q2, q3⟩ := g
      rw [hr p.1 p.2 q.1 q2 q.2 q3 q1]
    · rw [not_nonempty_iff_eq_empty.1 g]; simp
  · rw [← ((Equiv.addRight d).prodCongr (Equiv.addRight e)).tsum_eq fun p : ℤ × ℤ => ((E'.V p.1 p.2 : ENNReal) / W) * lv S' p.1 p.2]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    have e1 : lv S' (p.1 + d) (p.2 + e) = lv S p.1 p.2 := by
      unfold lv
      rw [← sh ((e : ℝ) / 4)]
      congr 1; ext q
      simp only [mem_preimage, mem_inter_iff, quart_shift]
      refine and_congr_left fun _ => ?_
      rw [← h]; push_cast; rw [add_div]
    rw [e1]
    by_cases g : ((fun y : ℝ => ((p.1 : ℝ) / 4, y)) ⁻¹' S ∩ quart p.2).Nonempty
    · obtain ⟨q, q1, q2⟩ := g
      rw [hv p.1 p.2 q q2 q1]
    · unfold lv; rw [not_nonempty_iff_eq_empty.1 g]; simp
  · rw [← ((Equiv.addRight e).prodCongr (Equiv.addRight d)).tsum_eq fun p : ℤ × ℤ => ((E'.H p.1 p.2 : ENNReal) / W) * lh S' p.1 p.2]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    have e1 : lh S' (p.1 + e) (p.2 + d) = lh S p.1 p.2 := by
      unfold lh
      rw [← sh ((d : ℝ) / 4)]
      congr 1; ext q
      simp only [mem_preimage, mem_inter_iff, quart_shift]
      refine and_congr_left fun _ => ?_
      rw [← h]; push_cast; rw [add_div]
    rw [e1]
    by_cases g : ((fun x : ℝ => (x, (p.1 : ℝ) / 4)) ⁻¹' S ∩ quart p.2).Nonempty
    · obtain ⟨q, q1, q2⟩ := g
      rw [hh p.1 p.2 q q2 q1]
    · unfold lh; rw [not_nonempty_iff_eq_empty.1 g]; simp

def PM.swap (E : PM) : PM := ⟨fun a b => E.rho b a, E.H, E.V⟩

/-- Mirror image in `x = K/8`. -/
def PM.flip (E : PM) (K : ℤ) : PM := ⟨fun a b => E.rho (K - 1 - a) b, fun a b => E.V (K - a) b, fun a b => E.H a (K - 1 - b)⟩

theorem vol_swap (A : Set (ℝ × ℝ)) : volume ((fun p : ℝ × ℝ => (p.2, p.1)) ⁻¹' A) = volume A :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage_equiv (f := MeasurableEquiv.prodComm) A

theorem vol_flip (K : ℝ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) : volume ((fun p : ℝ × ℝ => (K - p.1, p.2)) ⁻¹' A) = volume A := by
  have h1 : MeasurePreserving (fun x : ℝ => K - x) volume volume :=
    ⟨by fun_prop, Measure.ext fun A hA => by rw [Measure.map_apply (by fun_prop) hA, vol_reflect]⟩
  exact (h1.prod (MeasurePreserving.id (volume : Measure ℝ))).measure_preimage hA.nullMeasurableSet

theorem PM.swap_measure (E : PM) (W : ℕ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    E.swap.measure W ((fun p : ℝ × ℝ => (p.2, p.1)) ⁻¹' S) = E.measure W S := by
  rw [E.measure_apply W hS, E.swap.measure_apply W ((measurable_snd.prodMk measurable_fst) hS), add_right_comm]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ rfl) rfl
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.prodComm_apply, Prod.swap, PM.swap]
  congr 1
  rw [← vol_swap (S ∩ _)]
  congr 1; ext q
  simp only [mem_preimage, mem_inter_iff, mem_prod]
  exact and_congr_right fun _ => and_comm

theorem PM.flip_measure (E : PM) (K : ℤ) (W : ℕ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (E.flip K).measure W ((fun p : ℝ × ℝ => ((K : ℝ) / 4 - p.1, p.2)) ⁻¹' S) = E.measure W S := by
  rw [E.measure_apply W hS, (E.flip K).measure_apply W ((by fun_prop : Measurable fun p : ℝ × ℝ => ((K : ℝ) / 4 - p.1, p.2)) hS)]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · rw [← ((Equiv.subLeft (K - 1)).prodCongr (Equiv.refl ℤ)).tsum_eq fun p : ℤ × ℤ => ((E.rho p.1 p.2 : ENNReal) / W) * volume (S ∩ quart p.1 ×ˢ quart p.2)]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply, PM.flip]
    congr 1
    rw [← vol_flip ((K : ℝ) / 4) (hS.inter ((quart_meas _).prod (quart_meas _)))]
    congr 1; ext q
    simp only [mem_preimage, mem_inter_iff, mem_prod, quart_flip]
  · rw [← ((Equiv.subLeft K).prodCongr (Equiv.refl ℤ)).tsum_eq fun p : ℤ × ℤ => ((E.V p.1 p.2 : ENNReal) / W) * lv S p.1 p.2]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply, PM.flip]
    congr 1
    unfold lv
    congr 1; ext q
    simp only [mem_preimage, mem_inter_iff]; push_cast; rw [sub_div]
  · rw [← ((Equiv.refl ℤ).prodCongr (Equiv.subLeft (K - 1))).tsum_eq fun p : ℤ × ℤ => ((E.H p.1 p.2 : ENNReal) / W) * lh S p.1 p.2]
    refine tsum_congr fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply, PM.flip]
    congr 1
    unfold lh
    rw [← vol_reflect ((K : ℝ) / 4) (_ ∩ quart (K - 1 - p.2))]
    congr 1; ext q
    simp only [mem_preimage, mem_inter_iff, quart_flip]

theorem PM.swap_sq (E : PM) (W : ℕ) (z : ℝ × ℝ) (c s : ℝ) : E.measure W (openSq 1 z c s) = E.swap.measure W (openSq 1 (z.2, z.1) s c) := by
  rw [← E.swap_measure W (measurable_openSq _ _ _)]
  congr 1; ext p
  have e1 : uc z c s (p.2, p.1) = uc (z.2, z.1) s c p := by unfold uc; ring
  have e2 : vc z c s (p.2, p.1) = -vc (z.2, z.1) s c p := by unfold vc; ring
  simp only [mem_preimage, openSq, mem_ofPred_eq, e1, e2, abs_neg]

theorem PM.flip_sq (E : PM) (K : ℤ) (W : ℕ) (z : ℝ × ℝ) (c s : ℝ) :
    E.measure W (openSq 1 z c s) = (E.flip K).measure W (openSq 1 ((K : ℝ) / 4 - z.1, z.2) (-c) s) := by
  rw [← E.flip_measure K W (measurable_openSq _ _ _)]
  congr 1; ext p
  have e1 : uc z c s ((K : ℝ) / 4 - p.1, p.2) = uc ((K : ℝ) / 4 - z.1, z.2) (-c) s p := by unfold uc; ring
  have e2 : vc z c s ((K : ℝ) / 4 - p.1, p.2) = -vc ((K : ℝ) / 4 - z.1, z.2) (-c) s p := by unfold vc; ring
  simp only [mem_preimage, openSq, mem_ofPred_eq, e1, e2, abs_neg]

/-- The model seen after a quarter turn of the window `[-3/4, 23/4]²`: `(x, y) ↦ (y, 5 - x)`. -/
def PM.turn (E : PM) : PM := E.swap.flip 20

theorem PM.turn_sq (E : PM) (W : ℕ) (z : ℝ × ℝ) (c s : ℝ) : E.measure W (openSq 1 z c s) = E.turn.measure W (openSq 1 (5 - z.2, z.1) c s) := by
  rw [E.swap_sq, E.swap.flip_sq 20, sq_turn]; norm_num [PM.turn]

theorem PM.turn4 (E : PM) : PM.turn^[4] E = E := by
  show E.turn.turn.turn.turn = E
  ext a b <;> simp [PM.turn, PM.swap, PM.flip]

theorem PM.turn_mod (E : PM) (r : ℕ) : PM.turn^[r] E = PM.turn^[r % 4] E := by
  conv_lhs => rw [← Nat.mod_add_div r 4, Function.iterate_add_apply, Function.iterate_mul]
  congr 1
  exact Function.iterate_fixed (PM.turn4 E) _

end SquareCover.Sound

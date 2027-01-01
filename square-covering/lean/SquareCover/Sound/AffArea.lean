import SquareCover.Sound.AffAcc
import SquareCover.Sound.Area

/-! Exact areas in the second-order checker: `tip`, `quad`, cells. -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

/-- Area of `A` below and to the left of `(X, Y)`. -/
noncomputable def G (A : Set (ℝ × ℝ)) (X Y : ℝ) : ℝ := (volume (A ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y})).toReal

theorem meas_quadrant (X Y : ℝ) : MeasurableSet {p : ℝ × ℝ | p.1 ≤ X ∧ p.2 ≤ Y} :=
  (measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_snd measurable_const)

theorem vol_x (X : ℝ) : volume {p : ℝ × ℝ | p.1 = X} = 0 := by
  have := vol_line 1 0 X (.inl one_ne_zero); simpa using this
theorem vol_y (Y : ℝ) : volume {p : ℝ × ℝ | p.2 = Y} = 0 := by
  have := vol_line 0 1 Y (.inr one_ne_zero); simpa using this

theorem toReal_union_inter {A B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (fA : volume A ≠ ⊤) (fB : volume B ≠ ⊤) :
    (volume (A ∪ B)).toReal + (volume (A ∩ B)).toReal = (volume A).toReal + (volume B).toReal := by
  rw [← ENNReal.toReal_add (measure_union_ne_top fA fB) (ne_top_of_le_ne_top fA (measure_mono inter_subset_left)),
    measure_union_add_inter A hB, ENNReal.toReal_add fA fB]

/-- Inclusion and exclusion for one cell. -/
theorem G_cell {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (fA : volume A ≠ ⊤) {X0 X1 Y0 Y1 : ℝ} (hX : X0 ≤ X1) (hY : Y0 ≤ Y1) :
    (volume (A ∩ Icc X0 X1 ×ˢ Icc Y0 Y1)).toReal + G A X0 Y1 + G A X1 Y0 = G A X1 Y1 + G A X0 Y0 := by
  have fin : ∀ B, volume (A ∩ B) ≠ ⊤ := fun B => ne_top_of_le_ne_top fA (measure_mono inter_subset_left)
  have ms : ∀ X Y, MeasurableSet (A ∩ {p : ℝ × ℝ | p.1 ≤ X ∧ p.2 ≤ Y}) := fun X Y => hA.inter (meas_quadrant X Y)
  have a := toReal_union_inter (ms X1 Y0) (fin {p | p.1 ≤ X0 ∧ p.2 ≤ Y1}) (fin _)
  have e1 : (A ∩ {p : ℝ × ℝ | p.1 ≤ X0 ∧ p.2 ≤ Y1}) ∩ (A ∩ {p | p.1 ≤ X1 ∧ p.2 ≤ Y0}) = A ∩ {p | p.1 ≤ X0 ∧ p.2 ≤ Y0} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h, a, b⟩, _, c, d⟩; exact ⟨h, a, d⟩
    · rintro ⟨h, a, b⟩; exact ⟨⟨h, a, b.trans hY⟩, h, a.trans hX, b⟩
  have b := toReal_union_inter (hA.inter (measurableSet_Icc.prod measurableSet_Icc : MeasurableSet (Icc X0 X1 ×ˢ Icc Y0 Y1)))
    (measure_union_ne_top (fin {p | p.1 ≤ X0 ∧ p.2 ≤ Y1}) (fin {p | p.1 ≤ X1 ∧ p.2 ≤ Y0})) (fin _)
  have e2 : ((A ∩ {p : ℝ × ℝ | p.1 ≤ X0 ∧ p.2 ≤ Y1}) ∪ (A ∩ {p | p.1 ≤ X1 ∧ p.2 ≤ Y0})) ∪ (A ∩ Icc X0 X1 ×ˢ Icc Y0 Y1) = A ∩ {p | p.1 ≤ X1 ∧ p.2 ≤ Y1} := by
    ext p; simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro ((⟨h, a, b⟩ | ⟨h, a, b⟩) | ⟨h, ⟨_, a⟩, _, b⟩)
      · exact ⟨h, a.trans hX, b⟩
      · exact ⟨h, a, b.trans hY⟩
      · exact ⟨h, a, b⟩
    · rintro ⟨h, a, b⟩
      rcases le_total p.1 X0 with c | c
      · exact .inl (.inl ⟨h, c, b⟩)
      · rcases le_total p.2 Y0 with d | d
        · exact .inl (.inr ⟨h, a, d⟩)
        · exact .inr ⟨h, ⟨c, a⟩, d, b⟩
  have e3 : volume (((A ∩ {p : ℝ × ℝ | p.1 ≤ X0 ∧ p.2 ≤ Y1}) ∪ (A ∩ {p | p.1 ≤ X1 ∧ p.2 ≤ Y0})) ∩ (A ∩ Icc X0 X1 ×ˢ Icc Y0 Y1)) = 0 := by
    refine measure_mono_null ?_ (measure_union_null (vol_x X0) (vol_y Y0))
    rintro p ⟨(⟨_, a, _⟩ | ⟨_, _, a⟩), _, ⟨c, _⟩, d, _⟩
    · exact .inl (le_antisymm a c)
    · exact .inr (le_antisymm a d)
  rw [e1] at a
  rw [e2, e3] at b
  unfold G
  simp only [ENNReal.toReal_zero, add_zero] at b
  linarith

/-- The cone with apex `v`. -/
def coneAt (c s : ℝ) (v : ℝ × ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ (p.1 - v.1) * c + (p.2 - v.2) * s ∧ 0 ≤ -(p.1 - v.1) * s + (p.2 - v.2) * c}

theorem meas_cone (c s : ℝ) (v : ℝ × ℝ) : MeasurableSet (coneAt c s v) :=
  (measurableSet_le measurable_const (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 - v.1) * c + (p.2 - v.2) * s)).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun p : ℝ × ℝ => -(p.1 - v.1) * s + (p.2 - v.2) * c))

theorem cone_shift (c s : ℝ) (v : ℝ × ℝ) (X Y : ℝ) :
    volume (coneAt c s v ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) = volume (tipSet c s (X - v.1) (Y - v.2)) := by
  rw [← measure_preimage_add volume v (coneAt c s v ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y})]
  congr 1; ext p
  simp only [coneAt, tipSet, mem_preimage, mem_inter_iff, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, le_sub_iff_add_le']
  exact and_assoc

theorem tip_zero {c s X Y : ℝ} (hc : 0 < c) (hs : 0 < s) (hY : Y ≤ 0) : volume (tipSet c s X Y) = 0 := by
  refine measure_mono_null (fun p hp => ?_) (vol_y Y)
  obtain ⟨a, b, _, d⟩ := hp
  have : 0 ≤ p.2 * (c * c + s * s) := by nlinarith
  have := nonneg_of_mul_nonneg_left this (by positivity)
  show p.2 = Y; linarith

theorem tip_fin {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (X Y : ℝ) : volume (tipSet c s X Y) ≠ ⊤ := by
  rcases le_total X 0 with h | h
  · rw [vol_G hc hs Y h]; exact ENNReal.ofReal_ne_top
  · have a := vol_split hc hs X Y
    rw [vol_split hc hs 0 Y, vol_G hc hs Y le_rfl, vol_E hc hs Y le_rfl] at a
    intro ht; rw [ht, top_add] at a
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩ a

theorem nsub_max (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_right]; exact sub_nonneg.2 (Nat.cast_le.2 h)
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left, Nat.cast_zero]; exact sub_nonpos.2 (Nat.cast_le.2 h)

section
variable {C S D : ℕ} (hC : 0 < C) (hS : 0 < S) (hD : 0 < D) (hCS : C * C + S * S = D * D)
include hC hS hD hCS

/-- `tip` is `2 S C · u² D²` times the area; lengths are in units `1/(u D)`. -/
theorem tip_eq {u : ℝ} (hu : 0 < u) (vx vy X Y : ℕ) :
    (Aff.tip C S (D * D) vx vy X Y : ℝ) = 2 * S * C * (u ^ 2 * D ^ 2) *
      G (coneAt (C / D) (S / D) (vx / (u * D), vy / (u * D))) (X / (u * D)) (Y / (u * D)) := by
  have C0 : (0 : ℝ) < C := by exact_mod_cast hC
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have E : (C : ℝ) ^ 2 + (S : ℝ) ^ 2 = (D : ℝ) ^ 2 := by
    have : ((C * C + S * S : ℕ) : ℝ) = ((D * D : ℕ) : ℝ) := by rw [hCS]
    push_cast at this; nlinarith
  have hc : (0 : ℝ) < C / D := by positivity
  have hs : (0 : ℝ) < S / D := by positivity
  have uD : 0 < u * D := by positivity
  have h1 : ((C : ℝ) / D) ^ 2 + (S / D) ^ 2 = 1 := by rw [div_pow, div_pow, ← add_div, E]; field_simp
  unfold G
  rw [cone_shift]
  simp only [← sub_div]
  unfold Aff.tip
  rcases le_or_gt Y vy with h | h
  · rw [Nat.ble_eq_true_of_le h, tip_zero hc hs (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Nat.cast_le.2 h)) uD.le)]; simp
  · have hf : Nat.ble Y vy = false := Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (by omega)
    have b0 : (0 : ℝ) < (Y : ℝ) - vy := sub_pos.2 (Nat.cast_lt.2 h)
    rw [hf, lemmaH5 hc hs h1 (div_pos b0 uD)]
    simp only [aforce_eq]
    have eb : ((Y - vy : ℕ) : ℝ) = Y - vy := Nat.cast_sub h.le
    rcases le_or_gt vx X with g | g
    · rw [Nat.ble_eq_true_of_le g, ite_eq_left (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 g)) uD.le)]
      simp only
      have ea : ((X - vx : ℕ) : ℝ) = X - vx := Nat.cast_sub g
      obtain ⟨w, hw⟩ : ∃ w, w = (Y - vy) * C - (X - vx) * S := ⟨_, rfl⟩
      rw [← hw]
      have w1 : w * w ≤ (Y - vy) * (Y - vy) * (D * D) := by
        have a1 : w ≤ (Y - vy) * C := by rw [hw]; exact Nat.sub_le _ _
        calc w * w ≤ ((Y - vy) * C) * ((Y - vy) * C) := Nat.mul_le_mul a1 a1
          _ = (Y - vy) * (Y - vy) * (C * C) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      have ew : (w : ℝ) = max 0 (((Y : ℝ) - vy) * C - (X - vx) * S) := by rw [hw, nsub_max]; push_cast [ea, eb]; rfl
      have em : max 0 (((Y : ℝ) - vy) / (u * D) * (C / D) - (X - vx) / (u * D) * (S / D)) = w / (u * D ^ 2) := by
        rw [ew, ← max_div_div_right (by positivity), zero_div]; congr 1; field_simp
      rw [em, Nat.cast_sub w1]; push_cast [eb]
      field_simp
    · have hf : Nat.ble vx X = false := Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (by omega)
      rw [hf, ite_eq_right (not_le.2 (div_neg_of_neg_of_pos (sub_neg.2 (Nat.cast_lt.2 g)) uD))]
      simp only
      have ea : ((vx - X : ℕ) : ℝ) = vx - X := Nat.cast_sub g.le
      obtain ⟨w, hw⟩ : ∃ w, w = (Y - vy) * S - (vx - X) * C := ⟨_, rfl⟩
      rw [← hw]
      have ew : (w : ℝ) = max 0 (((Y : ℝ) - vy) * S - (vx - X) * C) := by rw [hw, nsub_max]; push_cast [ea, eb]; rfl
      have em : max 0 (((Y : ℝ) - vy) / (u * D) * (S / D) + (X - vx) / (u * D) * (C / D)) = w / (u * D ^ 2) := by
        rw [ew, ← max_div_div_right (by positivity), zero_div]; congr 1; field_simp; ring
      rw [em]; push_cast
      field_simp

end

/-- Closed rectangle with lowest corner `v`, sides `a`, `b`. -/
def rectAt (c s : ℝ) (v : ℝ × ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | (0 ≤ (p.1 - v.1) * c + (p.2 - v.2) * s ∧ (p.1 - v.1) * c + (p.2 - v.2) * s ≤ a) ∧
    0 ≤ -(p.1 - v.1) * s + (p.2 - v.2) * c ∧ -(p.1 - v.1) * s + (p.2 - v.2) * c ≤ b}

theorem meas_rectAt (c s : ℝ) (v : ℝ × ℝ) (a b : ℝ) : MeasurableSet (rectAt c s v a b) := by
  have m1 : Measurable fun p : ℝ × ℝ => (p.1 - v.1) * c + (p.2 - v.2) * s := by fun_prop
  have m2 : Measurable fun p : ℝ × ℝ => -(p.1 - v.1) * s + (p.2 - v.2) * c := by fun_prop
  exact ((measurableSet_le measurable_const m1).inter (measurableSet_le m1 measurable_const)).inter
    ((measurableSet_le measurable_const m2).inter (measurableSet_le m2 measurable_const))

/-- The rectangle as a signed sum of four cones. -/
theorem G_rect {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (v : ℝ × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : ℝ) :
    G (rectAt c s v a b) X Y + G (coneAt c s (v.1 + a * c, v.2 + a * s)) X Y + G (coneAt c s (v.1 - b * s, v.2 + b * c)) X Y =
      G (coneAt c s v) X Y + G (coneAt c s (v.1 + a * c - b * s, v.2 + a * s + b * c)) X Y := by
  have fin : ∀ w, volume (coneAt c s w ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) ≠ ⊤ := fun w => by rw [cone_shift]; exact tip_fin hc hs _ _
  have ms : ∀ w, MeasurableSet (coneAt c s w ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) := fun w => (meas_cone c s w).inter (meas_quadrant X Y)
  have u1 : ∀ p : ℝ × ℝ, (p.1 - (v.1 + a * c)) * c + (p.2 - (v.2 + a * s)) * s = (p.1 - v.1) * c + (p.2 - v.2) * s - a := fun p => by linear_combination -a * h1
  have u2 : ∀ p : ℝ × ℝ, -(p.1 - (v.1 + a * c)) * s + (p.2 - (v.2 + a * s)) * c = -(p.1 - v.1) * s + (p.2 - v.2) * c := fun p => by ring
  have u3 : ∀ p : ℝ × ℝ, (p.1 - (v.1 - b * s)) * c + (p.2 - (v.2 + b * c)) * s = (p.1 - v.1) * c + (p.2 - v.2) * s := fun p => by ring
  have u4 : ∀ p : ℝ × ℝ, -(p.1 - (v.1 - b * s)) * s + (p.2 - (v.2 + b * c)) * c = -(p.1 - v.1) * s + (p.2 - v.2) * c - b := fun p => by linear_combination -b * h1
  have u5 : ∀ p : ℝ × ℝ, (p.1 - (v.1 + a * c - b * s)) * c + (p.2 - (v.2 + a * s + b * c)) * s = (p.1 - v.1) * c + (p.2 - v.2) * s - a := fun p => by linear_combination -a * h1
  have u6 : ∀ p : ℝ × ℝ, -(p.1 - (v.1 + a * c - b * s)) * s + (p.2 - (v.2 + a * s + b * c)) * c = -(p.1 - v.1) * s + (p.2 - v.2) * c - b := fun p => by linear_combination -b * h1
  have k1 := toReal_union_inter (ms (v.1 - b * s, v.2 + b * c)) (fin (v.1 + a * c, v.2 + a * s)) (fin _)
  have e1 : (coneAt c s (v.1 + a * c, v.2 + a * s) ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) ∩ (coneAt c s (v.1 - b * s, v.2 + b * c) ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) =
      coneAt c s (v.1 + a * c - b * s, v.2 + a * s + b * c) ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y} := by
    ext p; simp only [coneAt, mem_inter_iff, mem_ofPred_eq, u1, u2, u3, u4, u5, u6]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, h⟩, ⟨a3, a4⟩, _⟩; exact ⟨⟨a1, a4⟩, h⟩
    · rintro ⟨⟨a1, a2⟩, h⟩; exact ⟨⟨⟨a1, by linarith⟩, h⟩, ⟨by linarith, a2⟩, h⟩
  have fR : volume (rectAt c s v a b ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) ≠ ⊤ :=
    ne_top_of_le_ne_top (fin v) (measure_mono fun p ⟨⟨⟨a1, _⟩, a2, _⟩, h⟩ => ⟨⟨a1, a2⟩, h⟩)
  have k2 := toReal_union_inter (((ms (v.1 + a * c, v.2 + a * s)).union (ms (v.1 - b * s, v.2 + b * c)))) fR
    (measure_union_ne_top (fin _) (fin _))
  have e2 : (rectAt c s v a b ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) ∪ ((coneAt c s (v.1 + a * c, v.2 + a * s) ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) ∪
      (coneAt c s (v.1 - b * s, v.2 + b * c) ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y})) = coneAt c s v ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y} := by
    ext p; simp only [coneAt, rectAt, mem_union, mem_inter_iff, mem_ofPred_eq, u1, u2, u3, u4]
    constructor
    · rintro (⟨⟨⟨a1, _⟩, a2, _⟩, h⟩ | ⟨⟨a1, a2⟩, h⟩ | ⟨⟨a1, a2⟩, h⟩)
      · exact ⟨⟨a1, a2⟩, h⟩
      · exact ⟨⟨by linarith, a2⟩, h⟩
      · exact ⟨⟨a1, by linarith⟩, h⟩
    · rintro ⟨⟨a1, a2⟩, h⟩
      rcases le_total ((p.1 - v.1) * c + (p.2 - v.2) * s) a with g1 | g1
      · rcases le_total (-(p.1 - v.1) * s + (p.2 - v.2) * c) b with g2 | g2
        · exact .inl ⟨⟨⟨a1, g1⟩, a2, g2⟩, h⟩
        · exact .inr (.inr ⟨⟨a1, by linarith⟩, h⟩)
      · exact .inr (.inl ⟨⟨by linarith, a2⟩, h⟩)
  have e3 : volume ((rectAt c s v a b ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) ∩ ((coneAt c s (v.1 + a * c, v.2 + a * s) ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}) ∪
      (coneAt c s (v.1 - b * s, v.2 + b * c) ∩ {p | p.1 ≤ X ∧ p.2 ≤ Y}))) = 0 := by
    refine measure_mono_null ?_ (measure_union_null (vol_line c s (a + v.1 * c + v.2 * s) (.inl hc.ne')) (vol_line (-s) c (b - v.1 * s + v.2 * c) (.inr hc.ne')))
    rintro p ⟨⟨⟨⟨_, a1⟩, _, a2⟩, _⟩, (⟨⟨b1, _⟩, _⟩ | ⟨⟨_, b2⟩, _⟩)⟩
    · refine .inl ?_
      rw [u1] at b1
      show c * p.1 + s * p.2 = _; linarith
    · refine .inr ?_
      rw [u4] at b2
      show -s * p.1 + c * p.2 = _; linarith
  rw [e1] at k1
  rw [e2, e3] at k2
  simp only [ENNReal.toReal_zero, add_zero] at k2
  unfold G; linarith

end SquareCover.Sound

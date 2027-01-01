import SquareCover.Sound.AffCells

/-! `areas` bounds the areas of the cells of an outer and an inner rectangle. -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

/-- Closed rectangle with centre `z` and half sides `a, b`. -/
def rectC (c s : ℝ) (z : ℝ × ℝ) (a b : ℝ) : Set (ℝ × ℝ) := {p | |uc z c s p| ≤ a ∧ |vc z c s p| ≤ b}

theorem rectC_eq {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) (a b : ℝ) :
    rectC c s z a b = rectAt c s (z.1 + b * s - a * c, z.2 - (a * s + b * c)) (2 * a) (2 * b) := by
  ext p
  have e1 : (p.1 - (z.1 + b * s - a * c)) * c + (p.2 - (z.2 - (a * s + b * c))) * s = uc z c s p + a := by
    unfold uc; linear_combination a * h1
  have e2 : -(p.1 - (z.1 + b * s - a * c)) * s + (p.2 - (z.2 - (a * s + b * c))) * c = vc z c s p + b := by
    unfold vc; linear_combination b * h1
  simp only [rectC, rectAt, mem_ofPred_eq, e1, e2, abs_le]
  constructor
  · rintro ⟨⟨a1, a2⟩, a3, a4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a1, a2⟩, a3, a4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

section
variable {C S D : ℕ} (hC : 0 < C) (hS : 0 < S) (hD : 0 < D) (hCS : C * C + S * S = D * D)
include hC hS hD hCS

theorem quad_eq {x y hu hv : ℕ} {R : Aff.Rect} (hR : R = ⟨C, S, D * D, x + hv * S - hu * C, y - (hu * S + hv * C),
      x + hv * S - hu * C + 2 * hu * C, y - (hu * S + hv * C) + 2 * hu * S,
      x + hv * S - hu * C - 2 * hv * S, y - (hu * S + hv * C) + 2 * hv * C,
      x + hv * S - hu * C + 2 * hu * C - 2 * hv * S, y - (hu * S + hv * C) + 2 * hu * S + 2 * hv * C⟩)
    (hx : hu * C + hv * S ≤ x) (hy : hu * S + hv * C ≤ y) {u : ℝ} (hu0 : 0 < u) (X Y : ℕ) :
    (Aff.quad R X Y : ℝ) = 2 * S * C * (u ^ 2 * D ^ 2) *
      G (rectC (C / D) (S / D) (x / (u * D), y / (u * D)) (hu / u) (hv / u)) (X / (u * D)) (Y / (u * D)) := by
  have C0 : (0 : ℝ) < C := by exact_mod_cast hC
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : ((C : ℝ) / D) ^ 2 + (S / D) ^ 2 = 1 := by
    have : ((C * C + S * S : ℕ) : ℝ) = ((D * D : ℕ) : ℝ) := by rw [hCS]
    push_cast at this
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]; linarith
  have t := tip_eq hC hS hD hCS hu0
  have K0 : 0 ≤ 2 * (S : ℝ) * C * (u ^ 2 * D ^ 2) := by positivity
  have g := G_rect (c := C / D) (s := S / D) (by positivity) (by positivity) h1
    ((x : ℝ) / (u * D) + hv / u * (S / D) - hu / u * (C / D), (y : ℝ) / (u * D) - (hu / u * (S / D) + hv / u * (C / D)))
    (a := 2 * (hu / u)) (b := 2 * (hv / u)) (by positivity) (by positivity) (X / (u * D)) (Y / (u * D))
  rw [← rectC_eq h1 ((x : ℝ) / (u * D), (y : ℝ) / (u * D))] at g
  have r0 : ((x + hv * S - hu * C : ℕ) : ℝ) = x + hv * S - hu * C := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s0 : ((y - (hu * S + hv * C) : ℕ) : ℝ) = y - (hu * S + hv * C) := by rw [Nat.cast_sub hy]; push_cast; ring
  have r2 : ((x + hv * S - hu * C - 2 * hv * S : ℕ) : ℝ) = x + hv * S - hu * C - 2 * hv * S := by
    rw [Nat.cast_sub (by have : 2 * hv * S = hv * S + hv * S := by ring
                         omega), r0]; push_cast; ring
  have r3 : ((x + hv * S - hu * C + 2 * hu * C - 2 * hv * S : ℕ) : ℝ) = x + hv * S - hu * C + 2 * hu * C - 2 * hv * S := by
    rw [Nat.cast_sub (by have : 2 * hv * S = hv * S + hv * S := by ring
                         omega)]; push_cast [r0]; ring
  have p0 : (((x + hv * S - hu * C : ℕ) : ℝ) / (u * D), ((y - (hu * S + hv * C) : ℕ) : ℝ) / (u * D)) =
      ((x : ℝ) / (u * D) + hv / u * (S / D) - hu / u * (C / D), (y : ℝ) / (u * D) - (hu / u * (S / D) + hv / u * (C / D))) := by
    rw [r0, s0]; ext <;> simp only <;> field_simp
  have p1 : (((x + hv * S - hu * C + 2 * hu * C : ℕ) : ℝ) / (u * D), ((y - (hu * S + hv * C) + 2 * hu * S : ℕ) : ℝ) / (u * D)) =
      ((x : ℝ) / (u * D) + hv / u * (S / D) - hu / u * (C / D) + 2 * (hu / u) * (C / D), (y : ℝ) / (u * D) - (hu / u * (S / D) + hv / u * (C / D)) + 2 * (hu / u) * (S / D)) := by
    push_cast [r0, s0]; ext <;> simp only <;> field_simp
  have p2 : (((x + hv * S - hu * C - 2 * hv * S : ℕ) : ℝ) / (u * D), ((y - (hu * S + hv * C) + 2 * hv * C : ℕ) : ℝ) / (u * D)) =
      ((x : ℝ) / (u * D) + hv / u * (S / D) - hu / u * (C / D) - 2 * (hv / u) * (S / D), (y : ℝ) / (u * D) - (hu / u * (S / D) + hv / u * (C / D)) + 2 * (hv / u) * (C / D)) := by
    push_cast [r2, s0]; ext <;> simp only <;> field_simp
  have p3 : (((x + hv * S - hu * C + 2 * hu * C - 2 * hv * S : ℕ) : ℝ) / (u * D), ((y - (hu * S + hv * C) + 2 * hu * S + 2 * hv * C : ℕ) : ℝ) / (u * D)) =
      ((x : ℝ) / (u * D) + hv / u * (S / D) - hu / u * (C / D) + 2 * (hu / u) * (C / D) - 2 * (hv / u) * (S / D),
        (y : ℝ) / (u * D) - (hu / u * (S / D) + hv / u * (C / D)) + 2 * (hu / u) * (S / D) + 2 * (hv / u) * (C / D)) := by
    push_cast [r3, s0]; ext <;> simp only <;> field_simp
  have T0 := t (x + hv * S - hu * C) (y - (hu * S + hv * C)) X Y
  have T1 := t (x + hv * S - hu * C + 2 * hu * C) (y - (hu * S + hv * C) + 2 * hu * S) X Y
  have T2 := t (x + hv * S - hu * C - 2 * hv * S) (y - (hu * S + hv * C) + 2 * hv * C) X Y
  have T3 := t (x + hv * S - hu * C + 2 * hu * C - 2 * hv * S) (y - (hu * S + hv * C) + 2 * hu * S + 2 * hv * C) X Y
  rw [p0] at T0
  rw [p1] at T1
  rw [p2] at T2
  rw [p3] at T3
  have g0 : 0 ≤ G (rectC (C / D) (S / D) (x / (u * D), y / (u * D)) (hu / u) (hv / u)) (X / (u * D)) (Y / (u * D)) := ENNReal.toReal_nonneg
  have key := congrArg (fun r => 2 * (S : ℝ) * C * (u ^ 2 * D ^ 2) * r) g
  simp only [mul_add, ← T0, ← T1, ← T2, ← T3] at key
  subst hR
  unfold Aff.quad
  simp only
  have m0 := mul_nonneg K0 g0
  rw [Nat.cast_sub]
  · push_cast; linarith
  · have : ((Aff.tip C S (D * D) (x + hv * S - hu * C + 2 * hu * C) (y - (hu * S + hv * C) + 2 * hu * S) X Y +
        Aff.tip C S (D * D) (x + hv * S - hu * C - 2 * hv * S) (y - (hu * S + hv * C) + 2 * hv * C) X Y : ℕ) : ℝ) ≤
      ((Aff.tip C S (D * D) (x + hv * S - hu * C) (y - (hu * S + hv * C)) X Y +
        Aff.tip C S (D * D) (x + hv * S - hu * C + 2 * hu * C - 2 * hv * S) (y - (hu * S + hv * C) + 2 * hu * S + 2 * hv * C) X Y : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_le.1 this

/-- One cell of a rectangle, exactly. -/
theorem quad_cell {x y hu hv : ℕ} {R : Aff.Rect} (hR : R = ⟨C, S, D * D, x + hv * S - hu * C, y - (hu * S + hv * C),
      x + hv * S - hu * C + 2 * hu * C, y - (hu * S + hv * C) + 2 * hu * S,
      x + hv * S - hu * C - 2 * hv * S, y - (hu * S + hv * C) + 2 * hv * C,
      x + hv * S - hu * C + 2 * hu * C - 2 * hv * S, y - (hu * S + hv * C) + 2 * hu * S + 2 * hv * C⟩)
    (hx : hu * C + hv * S ≤ x) (hy : hu * S + hv * C ≤ y) {u : ℝ} (hu0 : 0 < u) {X0 X1 Y0 Y1 : ℕ} (hX : X0 ≤ X1) (hY : Y0 ≤ Y1) :
    (((Aff.quad R X1 Y1 + Aff.quad R X0 Y0) - (Aff.quad R X1 Y0 + Aff.quad R X0 Y1) : ℕ) : ℝ) = 2 * S * C * (u ^ 2 * D ^ 2) *
      (volume (rectC (C / D) (S / D) (x / (u * D), y / (u * D)) (hu / u) (hv / u) ∩
        Icc ((X0 : ℝ) / (u * D)) (X1 / (u * D)) ×ˢ Icc ((Y0 : ℝ) / (u * D)) (Y1 / (u * D)))).toReal := by
  have q := quad_eq hC hS hD hCS hR hx hy hu0
  have C0 : (0 : ℝ) < C := by exact_mod_cast hC
  have S0 : (0 : ℝ) < S := by exact_mod_cast hS
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : ((C : ℝ) / D) ^ 2 + (S / D) ^ 2 = 1 := by
    have : ((C * C + S * S : ℕ) : ℝ) = ((D * D : ℕ) : ℝ) := by rw [hCS]
    push_cast at this
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]; linarith
  have K0 : 0 ≤ 2 * (S : ℝ) * C * (u ^ 2 * D ^ 2) := by positivity
  set A := rectC (C / D) (S / D) (x / (u * D), y / (u * D)) (hu / u) (hv / u) with hA
  have mA : MeasurableSet A := by rw [hA, rectC_eq h1]; exact meas_rectAt _ _ _ _ _
  have fA : volume A ≠ ⊤ := by
    have hsub : A ⊆ Icc ((x : ℝ) / (u * D) - (hu / u + hv / u)) (x / (u * D) + (hu / u + hv / u)) ×ˢ Icc ((y : ℝ) / (u * D) - (hu / u + hv / u)) (y / (u * D) + (hu / u + hv / u)) := by
      rintro p ⟨a, b⟩
      have hc1 : (C : ℝ) / D ≤ 1 := by nlinarith [sq_nonneg ((S : ℝ) / D), show (0 : ℝ) < C / D by positivity]
      have hs1 : (S : ℝ) / D ≤ 1 := by nlinarith [sq_nonneg ((C : ℝ) / D), show (0 : ℝ) < S / D by positivity]
      have hc0 : (0 : ℝ) ≤ C / D := by positivity
      have hs0 : (0 : ℝ) ≤ S / D := by positivity
      have e1 : p.1 - x / (u * D) = uc (x / (u * D), y / (u * D)) (C / D) (S / D) p * (C / D) - vc (x / (u * D), y / (u * D)) (C / D) (S / D) p * (S / D) := by
        unfold uc vc; linear_combination -(p.1 - x / (u * D)) * h1
      have e2 : p.2 - y / (u * D) = uc (x / (u * D), y / (u * D)) (C / D) (S / D) p * (S / D) + vc (x / (u * D), y / (u * D)) (C / D) (S / D) p * (C / D) := by
        unfold uc vc; linear_combination -(p.2 - y / (u * D)) * h1
      have m : ∀ {t w B : ℝ}, |t| ≤ B → 0 ≤ w → w ≤ 1 → |t * w| ≤ B := fun {t w B} h0 h1 h2 => by
        rw [abs_mul, abs_of_nonneg h1]; exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h0
      have a1 := abs_le.1 (m a hc0 hc1)
      have a2 := abs_le.1 (m b hs0 hs1)
      have a3 := abs_le.1 (m a hs0 hs1)
      have a4 := abs_le.1 (m b hc0 hc1)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have uD : 0 < u * D := by positivity
  have g := G_cell mA fA (X0 := X0 / (u * D)) (X1 := X1 / (u * D)) (Y0 := Y0 / (u * D)) (Y1 := Y1 / (u * D))
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hX) uD.le) (div_le_div_of_nonneg_right (Nat.cast_le.2 hY) uD.le)
  have key := congrArg (fun r => 2 * (S : ℝ) * C * (u ^ 2 * D ^ 2) * r) g
  simp only [mul_add, ← q] at key
  have m0 := mul_nonneg K0 (ENNReal.toReal_nonneg (a := volume (A ∩ Icc ((X0 : ℝ) / (u * D)) (X1 / (u * D)) ×ˢ Icc ((Y0 : ℝ) / (u * D)) (Y1 / (u * D)))))
  rw [Nat.cast_sub]
  · push_cast; linarith
  · have : ((Aff.quad R X1 Y0 + Aff.quad R X0 Y1 : ℕ) : ℝ) ≤ ((Aff.quad R X1 Y1 + Aff.quad R X0 Y0 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.1 this

end

/-- What the checker knows about the cells of its table. -/
structure CellsOK (cells : List (List (ℕ × ℕ))) : Prop where
  len : cells.length = 7
  row : ∀ row ∈ cells, row.length = 7 ∧ ∀ c ∈ row, SmallC c

/-- The cell `[a/4, (a+1)/4] × [b/4, (b+1)/4]`. -/
noncomputable def cellR (a b : ℕ) : Set (ℝ × ℝ) := Icc ((a : ℝ) / 4) ((a + 1 : ℝ) / 4) ×ˢ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)

theorem areas_sound {T : Aff.Tab} {tm : ℕ} {xc yc : ℤ} {ex ey dt p n b : ℕ} {k : ℕ → ℕ → Bool}
    (h : Aff.areas T tm xc yc ex ey dt p n k = true) (t0 : 0 < tm) (t1 : tm < 1048576) (hT : CellsOK T.cells) (hb : BP p n b)
    (hl : b + 2 ^ 42 < 2 ^ 48) :
    ∃ (p' n' : ℕ) (q q' : ℕ → ℕ → ℕ) (eu ev : ℕ), k p' n' = true ∧ BP p' n' (b + 2 ^ 42) ∧
      (∀ m, (dig p' m : ℝ) - dig n' m = dig p m - dig n m + ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range 7,
        ((dig ((T.cells.getD j []).getD i (0, 0)).1 m : ℝ) * q j i - dig ((T.cells.getD j []).getD i (0, 0)).2 m * q' j i)) ∧
      ((dt : ℝ) + 3 + cos (ang (tm / 2 ^ 20)) * ex + sin (ang (tm / 2 ^ 20)) * ey ≤ eu ∧
        (dt : ℝ) + 3 + sin (ang (tm / 2 ^ 20)) * ex + cos (ang (tm / 2 ^ 20)) * ey ≤ ev ∧ eu ≤ 8388608 ∧ ev ≤ 8388608) ∧
      ∀ j < 7, ∀ i < 7,
        16777216 * (volume (rectC (cos (ang (tm / 2 ^ 20))) (sin (ang (tm / 2 ^ 20))) ((xc : ℝ) / 2 ^ 24 + 4, (yc : ℝ) / 2 ^ 24 + 4)
          (1 / 2 + eu / 2 ^ 24) (1 / 2 + ev / 2 ^ 24) ∩ cellR (13 + i) (13 + j))).toReal ≤ q j i ∧
        (q' j i : ℝ) ≤ 16777216 * (volume (rectC (cos (ang (tm / 2 ^ 20))) (sin (ang (tm / 2 ^ 20))) ((xc : ℝ) / 2 ^ 24 + 4, (yc : ℝ) / 2 ^ 24 + 4)
          (1 / 2 - eu / 2 ^ 24) (1 / 2 - ev / 2 ^ 24) ∩ cellR (13 + i) (13 + j))).toReal := by
  unfold Aff.areas at h
  simp only [aforce_eq] at h
  have tt : tm * tm < 1099511627776 := (Nat.mul_lt_mul'' t1 t1).trans_eq (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C, C = 1099511627776 - tm * tm := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2097152 * tm := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 1099511627776 + tm * tm := ⟨_, rfl⟩
  rw [← hC, ← hS, ← hD] at h
  have pC : 0 < C := by omega
  have pS : 0 < S := by omega
  have pD : 0 < D := by omega
  have rC : (C : ℝ) = 1099511627776 - tm * tm := by rw [hC, Nat.cast_sub tt.le]; push_cast; ring
  have rS : (S : ℝ) = 2097152 * tm := by rw [hS]; push_cast; ring
  have rD : (D : ℝ) = 1099511627776 + tm * tm := by rw [hD]; push_cast; ring
  have hCS : C * C + S * S = D * D := by
    have : ((C * C + S * S : ℕ) : ℝ) = ((D * D : ℕ) : ℝ) := by push_cast; rw [rC, rS, rD]; ring
    exact_mod_cast this
  have C0 : (0 : ℝ) < C := by exact_mod_cast pC
  have S0 : (0 : ℝ) < S := by exact_mod_cast pS
  have D0 : (0 : ℝ) < D := by exact_mod_cast pD
  have ec : cos (ang ((tm : ℝ) / 2 ^ 20)) = C / D := by
    rw [cos_ang, rC, rD, div_eq_div_iff (by positivity) (by positivity)]; ring
  have es : sin (ang ((tm : ℝ) / 2 ^ 20)) = S / D := by
    rw [sin_ang, rS, rD, div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [ec, es]
  obtain ⟨eu, heu⟩ : ∃ eu, eu = dt + (C * ex + S * ey) / D + 4 := ⟨_, rfl⟩
  obtain ⟨ev, hev⟩ : ∃ ev, ev = dt + (S * ex + C * ey) / D + 4 := ⟨_, rfl⟩
  rw [← heu, ← hev] at h
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = (Int.add xc 67108864).toNat := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = (Int.add yc 67108864).toNat := ⟨_, rfl⟩
  rw [← hX0, ← hY0] at h
  split at h
  · simp at h
  next ht =>
  simp only [Bool.and_eq_true] at ht
  obtain ⟨g1, g2, g3, g4⟩ := ht
  have g1 := Nat.le_of_ble_eq_true g1
  have g2 := Nat.le_of_ble_eq_true g2
  have g3 := Nat.le_of_ble_eq_true g3
  have g4 := Nat.le_of_ble_eq_true g4
  have x0 : (X0 : ℝ) = xc + 67108864 := by
    have : (X0 : ℤ) = xc + 67108864 := by
      have e : Int.add xc 67108864 = xc + 67108864 := rfl
      rw [e] at hX0; omega
    exact_mod_cast this
  have y0 : (Y0 : ℝ) = yc + 67108864 := by
    have : (Y0 : ℤ) = yc + 67108864 := by
      have e : Int.add yc 67108864 = yc + 67108864 := rfl
      rw [e] at hY0; omega
    exact_mod_cast this
  unfold Aff.rect at h
  simp only [aforce_eq] at h
  have h := rowq_sound _ _ _ _ _ _ h
  have h := rowq_sound _ _ _ _ _ _ h
  have den0 : 0 < 2 * S * C * (D * D) * 16777216 := by positivity
  have hl' : b + T.cells.length * 2 ^ 39 < 2 ^ 48 := by rw [hT.len]; exact lt_of_le_of_lt (Nat.add_le_add_left (by norm_num) _) hl
  obtain ⟨p', n', q, q', hk, B, V, I⟩ := cellsum_sound den0 T.cells _ p n b k hT.row hb hl' h
  rw [hT.len] at B V I
  have fl : ∀ A B : ℕ, (A : ℝ) / D ≤ ((A / D : ℕ) : ℝ) + 1 := by
    intro A _
    rw [div_le_iff₀ D0]
    have a1 := Nat.div_add_mod A D
    have a2 := Nat.mod_lt A pD
    have : A ≤ (A / D + 1) * D := by rw [add_mul, one_mul, mul_comm]; omega
    exact_mod_cast this
  refine ⟨p', n', q, q', eu, ev, hk, B.mono (Nat.add_le_add_left (by norm_num) _), V, ⟨?_, ?_, g3, g4⟩, ?_⟩
  · have := fl (C * ex + S * ey) 0
    rw [heu]; push_cast at this ⊢
    have e : (C : ℝ) / D * ex + S / D * ey = (C * ex + S * ey) / D := by ring
    linarith
  · have := fl (S * ex + C * ey) 0
    rw [hev]; push_cast at this ⊢
    have e : (S : ℝ) / D * ex + C / D * ey = (S * ex + C * ey) / D := by ring
    linarith
  · intro j hj i hi
    obtain ⟨I1, I2⟩ := I j hj i hi
    have CD : C ≤ D := by omega
    have SD : S ≤ D := Nat.mul_self_le_mul_self_iff.1 (by rw [← hCS]; exact Nat.le_add_left _ _)
    have big : ∀ hu hv : ℕ, hu ≤ 16777216 → hv ≤ 16777216 → ∀ Z, 33554432 ≤ Z → hu * C + hv * S ≤ Z * D ∧ hu * S + hv * C ≤ Z * D := by
      intro hu hv a1 a2 Z hZ
      have b1 := Nat.mul_le_mul a1 CD
      have b2 := Nat.mul_le_mul a2 SD
      have b3 := Nat.mul_le_mul a1 SD
      have b4 := Nat.mul_le_mul a2 CD
      have b5 := Nat.mul_le_mul_right D hZ
      constructor <;> omega
    have u0 : (0 : ℝ) < 16777216 := by norm_num
    have mono : ∀ a : ℕ, 13 * (4194304 * D) + a * (4194304 * D) ≤ 13 * (4194304 * D) + (a + 1) * (4194304 * D) := fun a => by
      rw [add_mul a 1]; omega
    have bp := big (8388608 + eu) (8388608 + ev) (by omega) (by omega)
    have bm := big (8388608 - eu) (8388608 - ev) (by omega) (by omega)
    have cp := quad_cell pC pS pD hCS rfl (bp X0 g1).1 (bp Y0 g2).2 u0 (mono i) (mono j)
    have cm := quad_cell pC pS pD hCS rfl (bm X0 g1).1 (bm Y0 g2).2 u0 (mono i) (mono j)
    have gr : ∀ a : ℕ, ((13 * (4194304 * D) + a * (4194304 * D) : ℕ) : ℝ) / (16777216 * D) = ((13 + a : ℕ) : ℝ) / 4 := by
      intro a; push_cast; field_simp; ring
    have gr' : ∀ a : ℕ, ((13 * (4194304 * D) + (a + 1) * (4194304 * D) : ℕ) : ℝ) / (16777216 * D) = (((13 + a : ℕ) : ℝ) + 1) / 4 := by
      intro a; push_cast; field_simp; ring
    have zx : ((X0 * D : ℕ) : ℝ) / (16777216 * D) = xc / 2 ^ 24 + 4 := by push_cast; rw [x0]; field_simp; ring
    have zy : ((Y0 * D : ℕ) : ℝ) / (16777216 * D) = yc / 2 ^ 24 + 4 := by push_cast; rw [y0]; field_simp; ring
    have hp1 : ∀ e : ℕ, ((8388608 + e : ℕ) : ℝ) / 16777216 = 1 / 2 + e / 2 ^ 24 := by intro e; push_cast; ring
    have hm1 : ∀ e : ℕ, e ≤ 8388608 → ((8388608 - e : ℕ) : ℝ) / 16777216 = 1 / 2 - e / 2 ^ 24 := by
      intro e he; rw [Nat.cast_sub he]; push_cast; ring
    rw [gr, gr', gr, gr', zx, zy, hp1, hp1] at cp
    rw [gr, gr', gr, gr', zx, zy, hm1 _ g3, hm1 _ g4] at cm
    have K : (0 : ℝ) < 2 * S * C * (16777216 * D ^ 2) := by positivity
    constructor
    · have I1' : (((_ : ℕ) : ℝ)) ≤ _ := Nat.cast_le.2 I1
      rw [cp] at I1'
      push_cast at I1'
      refine le_of_mul_le_mul_left ?_ K
      unfold cellR
      push_cast at I1' ⊢
      calc _ = _ := by ring
        _ ≤ _ := I1'
        _ = _ := by ring
    · have I2' : (((_ : ℕ) : ℝ)) ≤ _ := Nat.cast_le.2 I2
      rw [cm] at I2'
      push_cast at I2'
      refine le_of_mul_le_mul_left ?_ K
      unfold cellR
      push_cast at I2' ⊢
      calc _ = _ := by ring
        _ ≤ _ := I2'
        _ = _ := by ring

end SquareCover.Sound

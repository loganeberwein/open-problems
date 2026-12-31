import SquareCover.Sound.Chords

/-! Soundness of the leaf test for tilts `≥ 1/16`. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

theorem abs_in {c h : ℕ} {X : ℝ} (H : In c h X) : |X - c| ≤ h := by
  unfold In at H; rw [abs_le]; constructor <;> linarith [H.1, H.2]

set_option maxHeartbeats 2000000 in
/-- **Leaf, tilts ≥ 1/16** (Lemmas 1, 2, 4, 5). -/
theorem boxOK_sound {T : Lines.Tab} {V : ℕ → ℕ → ℕ} {n β N lim W e : ℕ} (hV : TableOK V n) (hT : PackOK T V n β N lim)
    (hW : 0 < W) (hlim : lim * 1000000 ≤ W * (1000000 + e) * 16777216)
    {x y t dx dy dt : ℕ} (_h1 : dx ≤ x) (_h2 : dy ≤ y) (_h3 : dt ≤ t) (m1 : dx ≤ 1048576) (m2 : dy ≤ 1048576) (m3 : dt ≤ 4096)
    (e1 : x + dx ≤ 2097152) (e2 : y + dy ≤ 2097152) (e3 : t + dt ≤ 442368) (e4 : 65536 ≤ t - dt)
    (h : Lines.boxOK T x y t dx dy dt = true) :
    ∀ X Y τ, In x dx X → In y dy Y → In t dt τ → Good (lineMeasure V n W) (e / 1000000) n X Y τ := by
  intro X Y τ hX hY hτ g h' g1 g2 h1 h2
  have t2 : t * t ≤ 442368 * 442368 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨C, hC⟩ : ∃ C, C = 1099511627776 - t * t := ⟨_, rfl⟩
  obtain ⟨Sn, hSn⟩ : ∃ Sn, Sn = 2097152 * t := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 1099511627776 + t * t := ⟨_, rfl⟩
  obtain ⟨hu, hhu⟩ : ∃ hu, hu = 8388608 + 16 * dt + Lines.ceil (C * dx + Sn * dy) D := ⟨_, rfl⟩
  obtain ⟨hv, hhv⟩ : ∃ hv, hv = 8388608 + 16 * dt + Lines.ceil (Sn * dx + C * dy) D := ⟨_, rfl⟩
  have pC : 0 < C := by omega
  have pS : 0 < Sn := by omega
  have pD : 0 < D := by omega
  have rC : (C : ℝ) = 1099511627776 - t * t := by rw [hC, Nat.cast_sub (by omega)]; push_cast; ring
  have rS : (Sn : ℝ) = 2097152 * t := by rw [hSn]; push_cast; ring
  have rD : (D : ℝ) = 1099511627776 + t * t := by rw [hD]; push_cast; ring
  have C0 : (0 : ℝ) < C := by exact_mod_cast pC
  have S0 : (0 : ℝ) < Sn := by exact_mod_cast pS
  have D0 : (0 : ℝ) < D := by exact_mod_cast pD
  have E1 : (C : ℝ) ^ 2 + (Sn : ℝ) ^ 2 = (D : ℝ) ^ 2 := by rw [rC, rS, rD]; ring
  have E2 : (Sn : ℝ) ^ 2 + (C : ℝ) ^ 2 = (D : ℝ) ^ 2 := by rw [add_comm]; exact E1
  have cs : (C : ℝ) + Sn ≤ 14143 / 10000 * D := by
    have : ((C : ℝ) + Sn) ^ 2 ≤ (14143 / 10000 * D) ^ 2 := by nlinarith [sq_nonneg ((C : ℝ) - Sn)]
    exact le_of_sq_le_sq this (by positivity)
  have rdx : (dx : ℝ) ≤ 1048576 := by exact_mod_cast m1
  have rdy : (dy : ℝ) ≤ 1048576 := by exact_mod_cast m2
  have rdt : (dt : ℝ) ≤ 4096 := by exact_mod_cast m3
  have dx0 : (0 : ℝ) ≤ dx := Nat.cast_nonneg _
  have dy0 : (0 : ℝ) ≤ dy := Nat.cast_nonneg _
  have cu : ∀ A B : ℕ, (A : ℝ) + B ≤ 14143 / 10000 * D → ((Lines.ceil (A * dx + B * dy) D : ℕ) : ℝ) ≤ 1483100 := by
    intro A B hAB
    have a := ceil_mul_lt (A * dx + B * dy) pD
    have a : ((Lines.ceil (A * dx + B * dy) D : ℕ) : ℝ) * D < A * dx + B * dy + D := by exact_mod_cast a
    refine le_of_mul_le_mul_right (a.le.trans ?_) D0
    have b1 := mul_le_mul_of_nonneg_left rdx (Nat.cast_nonneg (α := ℝ) A)
    have b2 := mul_le_mul_of_nonneg_left rdy (Nat.cast_nonneg (α := ℝ) B)
    nlinarith
  have uu : (hu : ℝ) ≤ 9940000 := by
    have := cu C Sn cs
    rw [hhu]; push_cast; linarith
  have uv : (hv : ℝ) ≤ 9940000 := by
    have := cu Sn C (by linarith)
    rw [hhv]; push_cast; linarith
  have H1 : (Sn : ℝ) * hu + C * hv ≤ 14100000 * D := by nlinarith
  have H2 : (C : ℝ) * hu + Sn * hv ≤ 14100000 * D := by nlinarith
  -- the test
  unfold Lines.boxOK at h
  simp only [force_eq] at h
  rw [← hC, ← hSn, ← hD, ← hhu, ← hhv, chords_eq, chords_eq] at h
  have acc2 : ∀ a b c d G L : ℕ, Nat.beq (Nat.land (L + (0 + c + d) - (0 + a + b)) G) G = Nat.beq (Nat.land (L + (c + d) - (a + b)) G) G := by
    intro a b c d G L; rw [zero_add, zero_add]
  rw [acc2] at h
  have rng : ∀ {P R : ℕ} (q : ℕ), q ≤ 2097152 → 0 < P → 0 < R → (P : ℝ) ^ 2 + (R : ℝ) ^ 2 = (D : ℝ) ^ 2 → (R : ℝ) * hu + P * hv ≤ 14100000 * D →
      ∀ x j, Nat.ble (hi2 P R D hu hv x j) (lo2 P R D hu hv x j) = false →
      12 * 4194304 ≤ q + lo2 P R D hu hv x j ∧ q + lo2 P R D hu hv x j ≤ q + hi2 P R D hu hv x j ∧ q + hi2 P R D hu hv x j < 21 * 4194304 := by
    intro P R q hq hP hR a b x j hb
    obtain ⟨r1, r2⟩ := chord_range (x := x) (j := j) hP hR pD a b
    have : ¬ hi2 P R D hu hv x j ≤ lo2 P R D hu hv x j := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hb; exact Bool.noConfusion hb
    omega
  -- Lemma 1
  have hθ : |ang (τ / 2 ^ 20) - ang (t / 2 ^ 20)| ≤ 2 * (dt / 2 ^ 20) := by
    refine (lemma1_ang _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 20 by positivity)]
    have : |τ - t| ≤ dt := abs_in hτ
    gcongr
  have ec : cos (ang ((t : ℝ) / 2 ^ 20)) = C / D := by
    rw [cos_ang, rC, rD, div_eq_div_iff (by positivity) (by positivity)]; ring
  have es : sin (ang ((t : ℝ) / 2 ^ 20)) = Sn / D := by
    rw [sin_ang, rS, rD, div_eq_div_iff (by positivity) (by positivity)]; ring
  have l1 : ∀ p ∈ openSq 1 ((g : ℝ) / 4 + X / 2 ^ 24, (h' : ℝ) / 4 + Y / 2 ^ 24) (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20))),
      |C * (p.1 * 16777216 - g * 4194304 - x) + Sn * (p.2 * 16777216 - h' * 4194304 - y)| < hu * D ∧
      |-Sn * (p.1 * 16777216 - g * 4194304 - x) + C * (p.2 * 16777216 - h' * 4194304 - y)| < hv * D := by
    intro p hp
    have hX' : |X - x| ≤ dx := abs_in hX
    have hY' : |Y - y| ≤ dy := abs_in hY
    have L := lemma1 (z₀ := ((g : ℝ) / 4 + x / 2 ^ 24, (h' : ℝ) / 4 + y / 2 ^ 24)) (dx := dx / 2 ^ 24) (dy := dy / 2 ^ 24) hθ
      (by simp only [add_sub_add_left_eq_sub]; rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 24 by positivity)]; gcongr)
      (by simp only [add_sub_add_left_eq_sub]; rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 24 by positivity)]; gcongr) hp
    rw [ec, es, abs_of_pos (div_pos C0 D0), abs_of_pos (div_pos S0 D0)] at L
    have gu := ceil_mul_ge (C * dx + Sn * dy) pD
    have gv := ceil_mul_ge (Sn * dx + C * dy) pD
    have gu : (C : ℝ) * dx + Sn * dy ≤ (Lines.ceil (C * dx + Sn * dy) D : ℕ) * D := by exact_mod_cast gu
    have gv : (Sn : ℝ) * dx + C * dy ≤ (Lines.ceil (Sn * dx + C * dy) D : ℕ) * D := by exact_mod_cast gv
    have q : (0 : ℝ) < 16777216 * D := by positivity
    have eu : uc ((g : ℝ) / 4 + x / 2 ^ 24, (h' : ℝ) / 4 + y / 2 ^ 24) (C / D) (Sn / D) p * (16777216 * D) =
        C * (p.1 * 16777216 - g * 4194304 - x) + Sn * (p.2 * 16777216 - h' * 4194304 - y) := by
      unfold uc; field_simp; ring
    have ev : vc ((g : ℝ) / 4 + x / 2 ^ 24, (h' : ℝ) / 4 + y / 2 ^ 24) (C / D) (Sn / D) p * (16777216 * D) =
        -Sn * (p.1 * 16777216 - g * 4194304 - x) + C * (p.2 * 16777216 - h' * 4194304 - y) := by
      unfold vc; field_simp; ring
    constructor
    · rw [← eu, abs_mul, abs_of_pos q]
      refine (mul_lt_mul_of_pos_right L.1 q).trans_le ?_
      rw [hhu]; push_cast
      have : (1 / 2 + 2 * ((dt : ℝ) / 2 ^ 20) / 2 + C / D * (dx / 2 ^ 24) + Sn / D * (dy / 2 ^ 24)) * (16777216 * D) =
        (8388608 + 16 * dt) * D + (C * dx + Sn * dy) := by field_simp; ring
      rw [this]; linarith
    · rw [← ev, abs_mul, abs_of_pos q]
      refine (mul_lt_mul_of_pos_right L.2 q).trans_le ?_
      rw [hhv]; push_cast
      have : (1 / 2 + 2 * ((dt : ℝ) / 2 ^ 20) / 2 + Sn / D * (dx / 2 ^ 24) + C / D * (dy / 2 ^ 24)) * (16777216 * D) =
        (8388608 + 16 * dt) * D + (Sn * dx + C * dy) := by field_simp; ring
      rw [this]; linarith
  -- the index of a line that is met
  have idx : ∀ (a : ℕ) (f : ℤ) (q : ℕ), q ≤ 2097152 → |(a : ℝ) * 4194304 - f * 4194304 - q| < 14100000 → ∃ j : ℕ, j < 8 ∧ (a : ℤ) = f + j - 3 := by
    intro a f q hq hd
    rw [abs_lt] at hd
    have hq' : (q : ℝ) ≤ 2097152 := by exact_mod_cast hq
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have b1 : (a : ℤ) - f < 4 := by
      have : (((a : ℤ) - f : ℤ) : ℝ) < 4 := by push_cast; nlinarith
      exact_mod_cast this
    have b2 : -4 < (a : ℤ) - f := by
      have : (-4 : ℝ) < (((a : ℤ) - f : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    exact ⟨((a : ℤ) - f + 3).toNat, by omega, by omega⟩
  have nb : ∀ {a b : ℕ} {w : ℝ}, (a : ℝ) < w → w < b → Nat.ble b a = false := by
    intro a b w h1 h2
    have : a < b := by exact_mod_cast h1.trans h2
    exact Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (by omega)
  refine leaf_core hV hT hW hlim (kV := fun j => Nat.ble (hi2 C Sn D hu hv x j) (lo2 C Sn D hu hv x j))
    (kH := fun j => Nat.ble (hi2 Sn C D hu hv y j) (lo2 Sn C D hu hv y j))
    (pV := fun j => y + hi2 C Sn D hu hv x j) (qV := fun j => y + lo2 C Sn D hu hv x j)
    (pH := fun j => x + hi2 Sn C D hu hv y j) (qH := fun j => x + lo2 Sn C D hu hv y j)
    (fun j _ hj => rng y (by omega) pC pS E1 H1 x j hj) (fun j _ hj => rng x (by omega) pS pC E2 H2 y j hj)
    h (measurable_openSq _ _ _) g1 g2 h1 h2 ?_ ?_
  · intro a w hw
    obtain ⟨k1, k2⟩ := l1 _ hw
    simp only at k1 k2
    rw [show (a : ℝ) / 4 * 16777216 = a * 4194304 by ring] at k1 k2
    have hd := w_bound (P := Sn) (R := C) (hu := hu) (hv := hv) pS pC pD E2 H2 (d := w * 16777216 - h' * 4194304 - y) (w := a * 4194304 - g * 4194304 - x)
      (by rw [add_comm]; exact k1) (by rw [← abs_neg]; convert k2 using 2; ring)
    obtain ⟨j, hj, ha⟩ := idx a g x (by omega) hd
    have ha' : (a : ℝ) = g + j - 3 := by exact_mod_cast ha
    have hdj : (a : ℝ) * 4194304 - g * 4194304 - x = (j + 1 : ℝ) * 4194304 - 16777216 - x := by rw [ha']; ring
    rw [hdj] at k1 k2
    obtain ⟨c1, c2⟩ := chord_mem pC pS pD E1 H1 k1 k2
    refine ⟨j, hj, ha, nb c1 c2, ?_, ?_⟩ <;> push_cast <;> linarith
  · intro a w hw
    obtain ⟨k1, k2⟩ := l1 _ hw
    simp only at k1 k2
    rw [show (a : ℝ) / 4 * 16777216 = a * 4194304 by ring] at k1 k2
    have hd := w_bound (P := C) (R := Sn) (hu := hu) (hv := hv) pC pS pD E1 H1 (d := w * 16777216 - g * 4194304 - x) (w := a * 4194304 - h' * 4194304 - y) k1 k2
    obtain ⟨j, hj, ha⟩ := idx a h' y (by omega) hd
    have ha' : (a : ℝ) = h' + j - 3 := by exact_mod_cast ha
    have hdj : (a : ℝ) * 4194304 - h' * 4194304 - y = (j + 1 : ℝ) * 4194304 - 16777216 - y := by rw [ha']; ring
    rw [hdj] at k1 k2
    obtain ⟨c1, c2⟩ := chord_mem (P := Sn) (R := C) pS pC pD E2 H2 (by rw [add_comm]; exact k1)
      (by rw [← abs_neg]; convert k2 using 2; ring)
    refine ⟨j, hj, ha, nb c1 c2, ?_, ?_⟩ <;> push_cast <;> linarith

end SquareCover.Sound

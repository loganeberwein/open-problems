import SquareCover.Sound.AffTiny4

/-! Tiny tilts on a side, part 5: all terms in polynomial form.  `E = (1 + t²)(1 - t²)`; near case `y = β/4 + off t q`,
mid case `y = β/4 + e`. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Half width of the square minus `1/2`. -/
noncomputable def h0 (t : ℝ) : ℝ := t * (1 - t) / (1 + t ^ 2)

/-- One integer line, at distance `d` to the right of the centre. -/
noncomputable def V1 (t y d : ℝ) : ℝ := cu linv (y + d * ta t + hc t) - cu linv (y + d * ta t - hc t)
/-- Two integer lines: the outer ends. -/
noncomputable def V2 (t y : ℝ) : ℝ := cu linv (y + t * (3 * t - 1) / (1 - t ^ 2) + 1 / 2) - cu linv (y - t * (3 * t - 1) / (1 - t ^ 2) - 1 / 2)

section
variable {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64)
include t0 t1

theorem v_one {y d : ℝ} (hd : -(1 / 2) + h0 t ≤ d ∧ d ≤ 1 / 2 - h0 t) :
    (y + d * ta t - hc t ≤ y + d * ta t + hc t ∧ ∀ u, ((11 : ℝ) / 4, u) ∈ openSq 1 (11 / 4 - d, y) (co t) (si t) → y + d * ta t - hc t ≤ u ∧ u ≤ y + d * ta t + hc t) ∧
    ((0 : ℝ) ≤ 0 ∧ ∀ u, ((15 : ℝ) / 4, u) ∈ openSq 1 (11 / 4 - d, y) (co t) (si t) → (0 : ℝ) ≤ u ∧ u ≤ 0) ∧
    ((co t + si t) / 2 ≤ 11 / 4 - d - 7 / 4 ∧ (co t + si t) / 2 ≤ 19 / 4 - (11 / 4 - d)) := by
  have hw := half_w t0 t1
  unfold h0 at hd
  have k := hc_eq t0 t1
  have k' := (kp t0 t1).1
  refine ⟨⟨by linarith, fun u hu => ?_⟩, ⟨le_rfl, fun u hu => absurd (far_h t0 t1 hu).1 (not_lt.2 ?_)⟩, by linarith, by linarith⟩
  · obtain ⟨a, b, _⟩ := chord_v t0 t1 hu
    simp only at a b
    rw [show (11 : ℝ) / 4 - (11 / 4 - d) = d by ring] at a b
    exact ⟨a, b⟩
  · simp only
    refine le_trans ?_ (le_abs_self _); linarith

theorem v_two {y δ : ℝ} (hd : -h0 t ≤ δ ∧ δ ≤ h0 t) {i j b : ℕ} (hij : i ≤ j) (hj : j ≤ 40) (hb : ∀ m, i ≤ m → m < j → linv m ≤ b)
    (hi : (i : ℝ) / 4 ≤ y - 1 / 2) (hi' : y + 1 / 2 ≤ (j : ℝ) / 4) :
    ∃ l h l' h' : ℝ, (l ≤ h ∧ ∀ u, ((11 : ℝ) / 4, u) ∈ openSq 1 (13 / 4 - δ, y) (co t) (si t) → l ≤ u ∧ u ≤ h) ∧
    (l' ≤ h' ∧ ∀ u, ((15 : ℝ) / 4, u) ∈ openSq 1 (13 / 4 - δ, y) (co t) (si t) → l' ≤ u ∧ u ≤ h') ∧
    ((co t + si t) / 2 ≤ 13 / 4 - δ - 7 / 4 ∧ (co t + si t) / 2 ≤ 19 / 4 - (13 / 4 - δ)) ∧ vm l h + vm l' h' ≤ V2 t y + b * t := by
  have hw := half_w t0 t1
  have hb2 := (hh_bd t0 t1).2
  have c0 := co_pos t0 t1
  have s0 := si_pos t0 t1
  have P := pP t0 t1
  have T := ta_bd t0 t1
  have cs : 0 < co t * si t := mul_pos c0 s0
  have len1 : y + (-(1 / 2) + δ) * ta t + hc t - (y - (1 / 2 + (-(1 / 2) + δ) * co t) / si t) = (h0 t + δ) / (co t * si t) := by
    unfold h0 ta hc co si; field_simp; ring
  have len2 : y + (1 / 2 - (1 / 2 + δ) * co t) / si t - (y + (1 / 2 + δ) * ta t - hc t) = (h0 t - δ) / (co t * si t) := by
    unfold h0 ta hc co si; field_simp; ring
  have ov : y + (1 / 2 - (1 / 2 + δ) * co t) / si t - (y - (1 / 2 + (-(1 / 2) + δ) * co t) / si t) = t := by
    unfold co si; field_simp; ring
  refine ⟨y - (1 / 2 + (-(1 / 2) + δ) * co t) / si t, y + (-(1 / 2) + δ) * ta t + hc t, y + (1 / 2 + δ) * ta t - hc t, y + (1 / 2 - (1 / 2 + δ) * co t) / si t,
    ⟨?_, fun u hu => ?_⟩, ⟨?_, fun u hu => ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (h0 t + δ) / (co t * si t) := div_nonneg (by linarith [hd.1]) cs.le
    linarith
  · obtain ⟨_, b, a, _⟩ := chord_v t0 t1 hu
    simp only at a b
    rw [show (11 : ℝ) / 4 - (13 / 4 - δ) = -(1 / 2) + δ by ring] at a b
    exact ⟨a, b⟩
  · have : 0 ≤ (h0 t - δ) / (co t * si t) := div_nonneg (by linarith [hd.2]) cs.le
    linarith
  · obtain ⟨a, _, _, b⟩ := chord_v t0 t1 hu
    simp only at a b
    rw [show (15 : ℝ) / 4 - (13 / 4 - δ) = 1 / 2 + δ by ring] at a b
    exact ⟨a, b⟩
  · unfold h0 at hd; linarith [hd.2]
  · unfold h0 at hd; linarith [hd.1]
  · -- outer ends by monotonicity, overlap by the slope
    have r1 : y + (-(1 / 2) + δ) * ta t + hc t ≤ y + t * (3 * t - 1) / (1 - t ^ 2) + 1 / 2 := by
      have e : t * (3 * t - 1) / (1 - t ^ 2) + 1 / 2 - ((-(1 / 2) + δ) * ta t + hc t) = 2 * t * (t - δ) / (1 - t ^ 2) := by unfold ta hc; field_simp; ring
      have : 0 ≤ 2 * t * (t - δ) / (1 - t ^ 2) := div_nonneg (mul_nonneg (by linarith) (by unfold h0 at hd; linarith [hd.2])) P.le
      linarith
    have r2 : y - t * (3 * t - 1) / (1 - t ^ 2) - 1 / 2 ≤ y + (1 / 2 + δ) * ta t - hc t := by
      have e : (1 / 2 + δ) * ta t - hc t + t * (3 * t - 1) / (1 - t ^ 2) + 1 / 2 = 2 * t * (t + δ) / (1 - t ^ 2) := by unfold ta hc; field_simp; ring
      have : 0 ≤ 2 * t * (t + δ) / (1 - t ^ 2) := div_nonneg (mul_nonneg (by linarith) (by unfold h0 at hd; linarith [hd.1])) P.le
      linarith
    have m1 := cu_mono linv r1
    have m2 := cu_mono linv r2
    have dl : |δ * co t / si t| ≤ (1 - t) / 2 := by
      rw [abs_div, abs_mul, abs_of_pos c0, abs_of_pos s0, div_le_iff₀ s0]
      have a : |δ| ≤ h0 t := abs_le.2 hd
      have hn : 0 ≤ h0 t := (abs_nonneg _).trans a
      calc |δ| * co t ≤ h0 t * co t := mul_le_mul_of_nonneg_right a c0.le
        _ ≤ h0 t * 1 := mul_le_mul_of_nonneg_left (by unfold co; rw [div_le_one (by positivity)]; nlinarith) hn
        _ = (1 - t) / 2 * si t := by unfold h0 si; field_simp
    have hs : (1 - co t) / si t = t := by unfold co si; field_simp; ring
    have dl := abs_le.1 dl
    have p1 : (1 / 2 + (-(1 / 2) + δ) * co t) / si t = t / 2 + δ * co t / si t := by
      rw [show 1 / 2 + (-(1 / 2) + δ) * co t = (1 - co t) / 2 + δ * co t by ring, add_div, div_right_comm, hs]
    have p2 : (1 / 2 - (1 / 2 + δ) * co t) / si t = t / 2 - δ * co t / si t := by
      rw [show 1 / 2 - (1 / 2 + δ) * co t = (1 - co t) / 2 - δ * co t by ring, sub_div, div_right_comm, hs]
    have sl := line_slope hij hj (b := b) (fun m a1 a2 => by exact_mod_cast hb m a1 a2) (l := y - (1 / 2 + (-(1 / 2) + δ) * co t) / si t) (h := y + (1 / 2 - (1 / 2 + δ) * co t) / si t)
      (by rw [p1]; linarith [dl.2]) (by linarith) (by rw [p2]; linarith [dl.1])
    rw [ov] at sl
    unfold vm V2
    linarith

/-- The mass in the near case. -/
theorem near_sum {x q : ℝ} (x0 : 2 ≤ x) (x1 : x ≤ 7 / 2) (q0 : t ≤ q) (q1 : q ≤ 1) {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) {l h l' h' : ℝ}
    (v1 : l ≤ h ∧ ∀ u, ((11 : ℝ) / 4, u) ∈ openSq 1 (x, β / 4 + off t q) (co t) (si t) → l ≤ u ∧ u ≤ h)
    (v2 : l' ≤ h' ∧ ∀ u, ((15 : ℝ) / 4, u) ∈ openSq 1 (x, β / 4 + off t q) (co t) (si t) → l' ≤ u ∧ u ≤ h')
    (v3 : (co t + si t) / 2 ≤ x - 7 / 4 ∧ (co t + si t) / 2 ≤ 19 / 4 - x) :
    sideM.win.measure 10000 (openSq 1 (x, β / 4 + off t q) (co t) (si t)) ≤ ENNReal.ofReal ((
      rr (β + 2) (x + Tl t (1 / 2 - off t q)) (x + Rr t (1 / 2 - off t q)) + rr (β + 1) (x + Lr t (1 / 4 - off t q)) (x + Rr t (1 / 4 - off t q)) +
      rr β (x + Lr t (0 - off t q)) (x + Rr t (0 - off t q)) + rr (β - 1) (x + Lr t (-(1 / 4) - off t q)) (x + Rr t (-(1 / 4) - off t q)) +
      rr (β - 2) (x + Lr t (-(1 / 2) - off t q)) (x + Br t (-(1 / 2) - off t q)) + (vm l h + vm l' h') + (10000 - gd t (β / 4 + off t q))) / 10000) := by
  have ob := off_bd t0 t1 q0 q1
  have hb := hh_bd t0 t1
  have hw := half_w t0 t1
  have b1 : (4 : ℝ) ≤ β := by exact_mod_cast hβ
  have b2 : (β : ℝ) ≤ 20 := by exact_mod_cast hβ'
  have P := pP t0 t1
  have lt : 0 ≤ (q - t) * (1 + t ^ 2) / (1 - t ^ 2) := div_nonneg (mul_nonneg (by linarith) (by positivity)) P.le
  have lb : 0 ≤ (1 - q) * (1 + t ^ 2) / (1 - t ^ 2) := div_nonneg (mul_nonneg (by linarith) (by positivity)) P.le
  have k := hc_eq t0 t1
  have k' := (kp t0 t1).1
  have R := pos_sum t0 t1 x0 x1 (y := β / 4 + off t q) (by linarith) (by linarith) hβ hβ'
    (fun a => if a = β + 2 then x + Tl t ((a : ℝ) / 4 - (β / 4 + off t q)) else x + Lr t ((a : ℝ) / 4 - (β / 4 + off t q)))
    (fun a => if a = β - 2 then x + Br t ((a : ℝ) / 4 - (β / 4 + off t q)) else x + Rr t ((a : ℝ) / 4 - (β / 4 + off t q))) (fun a a1 a2 => ?_) (fun a ha => ?_) v1 v2 v3
  · have e2 : ((β + 2 : ℕ) : ℝ) / 4 - (β / 4 + off t q) = 1 / 2 - off t q := by push_cast; ring
    have e1 : ((β + 1 : ℕ) : ℝ) / 4 - (β / 4 + off t q) = 1 / 4 - off t q := by push_cast; ring
    have e0 : (β : ℝ) / 4 - (β / 4 + off t q) = 0 - off t q := by ring
    have e1' : ((β - 1 : ℕ) : ℝ) / 4 - (β / 4 + off t q) = -(1 / 4) - off t q := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2' : ((β - 2 : ℕ) : ℝ) / 4 - (β / 4 + off t q) = -(1 / 2) - off t q := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only at R
    rw [ite_eq_left (c := True) trivial, ite_eq_right (c := β + 2 = β - 2) (by omega), ite_eq_right (c := β + 1 = β + 2) (by omega), ite_eq_right (c := β + 1 = β - 2) (by omega),
      ite_eq_right (c := β = β + 2) (by omega), ite_eq_right (c := β = β - 2) (by omega), ite_eq_right (c := β - 1 = β + 2) (by omega), ite_eq_right (c := β - 1 = β - 2) (by omega),
      ite_eq_right (c := β - 2 = β + 2) (by omega), ite_eq_left (c := True) trivial, e2, e1, e0, e1', e2'] at R
    exact R
  · refine ⟨?_, fun u hu => ?_⟩
    · split_ifs with c1 c2 c2
      · omega
      · subst c1
        rw [show ((β + 2 : ℕ) : ℝ) / 4 - (β / 4 + off t q) = 1 / 2 - off t q by push_cast; ring]
        have := len_top t0 t1 (q := q); linarith
      · subst c2
        rw [show ((β - 2 : ℕ) : ℝ) / 4 - (β / 4 + off t q) = -(1 / 2) - off t q by rw [Nat.cast_sub (by omega)]; push_cast; ring]
        have := len_bot t0 t1 (q := q); linarith
      · unfold Lr Rr; linarith
    · obtain ⟨g1, g2, g3, g4⟩ := chord_h t0 t1 hu
      simp only at g1 g2 g3 g4
      split_ifs <;> constructor <;> assumption
  · rw [hw]
    rcases ha with ha | ha
    · have : (β : ℝ) + 3 ≤ a := by exact_mod_cast (show β + 3 ≤ a by omega)
      refine le_trans ?_ (le_abs_self _); linarith [ob.2]
    · have : (a : ℝ) + 3 ≤ β := by exact_mod_cast (show a + 3 ≤ β by omega)
      rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith [ob.1]

/-- The mass in the mid case. -/
theorem mid_sum {x e : ℝ} (x0 : 2 ≤ x) (x1 : x ≤ 7 / 2) (e0 : h0 t ≤ e) (e1 : e ≤ 1 / 4 - h0 t) {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) {l h l' h' : ℝ}
    (v1 : l ≤ h ∧ ∀ u, ((11 : ℝ) / 4, u) ∈ openSq 1 (x, β / 4 + e) (co t) (si t) → l ≤ u ∧ u ≤ h)
    (v2 : l' ≤ h' ∧ ∀ u, ((15 : ℝ) / 4, u) ∈ openSq 1 (x, β / 4 + e) (co t) (si t) → l' ≤ u ∧ u ≤ h')
    (v3 : (co t + si t) / 2 ≤ x - 7 / 4 ∧ (co t + si t) / 2 ≤ 19 / 4 - x) :
    sideM.win.measure 10000 (openSq 1 (x, β / 4 + e) (co t) (si t)) ≤ ENNReal.ofReal ((
      rr (β + 2) (x + Lr t (1 / 2 - e)) (x + Rr t (1 / 2 - e)) + rr (β + 1) (x + Lr t (1 / 4 - e)) (x + Rr t (1 / 4 - e)) +
      rr β (x + Lr t (0 - e)) (x + Rr t (0 - e)) + rr (β - 1) (x + Lr t (-(1 / 4) - e)) (x + Rr t (-(1 / 4) - e)) +
      (vm l h + vm l' h') + (10000 - gd t (β / 4 + e))) / 10000) := by
  have hb := hh_bd t0 t1
  have hw := half_w t0 t1
  have hd : 0 < h0 t := hb.1
  have b1 : (4 : ℝ) ≤ β := by exact_mod_cast hβ
  have b2 : (β : ℝ) ≤ 20 := by exact_mod_cast hβ'
  have k := hc_eq t0 t1
  have k' := (kp t0 t1).1
  have R := pos_sum t0 t1 x0 x1 (y := β / 4 + e) (by linarith) (by linarith) hβ hβ'
    (fun a => if a = β - 2 then 0 else x + Lr t ((a : ℝ) / 4 - (β / 4 + e)))
    (fun a => if a = β - 2 then 0 else x + Rr t ((a : ℝ) / 4 - (β / 4 + e))) (fun a a1 a2 => ?_) (fun a ha => ?_) v1 v2 v3
  · have e2 : ((β + 2 : ℕ) : ℝ) / 4 - (β / 4 + e) = 1 / 2 - e := by push_cast; ring
    have e1 : ((β + 1 : ℕ) : ℝ) / 4 - (β / 4 + e) = 1 / 4 - e := by push_cast; ring
    have e0 : (β : ℝ) / 4 - (β / 4 + e) = 0 - e := by ring
    have e1' : ((β - 1 : ℕ) : ℝ) / 4 - (β / 4 + e) = -(1 / 4) - e := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have z : rr (β - 2) 0 0 = 0 := by unfold rr; split_ifs <;> simp [rm_nil]
    simp only at R
    rw [ite_eq_right (c := β + 2 = β - 2) (by omega), ite_eq_right (c := β + 2 = β - 2) (by omega), ite_eq_right (c := β + 1 = β - 2) (by omega), ite_eq_right (c := β + 1 = β - 2) (by omega),
      ite_eq_right (c := β = β - 2) (by omega), ite_eq_right (c := β = β - 2) (by omega), ite_eq_right (c := β - 1 = β - 2) (by omega), ite_eq_right (c := β - 1 = β - 2) (by omega),
      ite_eq_left (c := True) trivial, ite_eq_left (c := True) trivial, z, add_zero, e2, e1, e0, e1'] at R
    exact R
  · split_ifs with c
    · refine ⟨le_rfl, fun u hu => absurd (far_h t0 t1 hu).2 (not_lt.2 ?_)⟩
      subst c; simp only
      rw [hw, Nat.cast_sub (by omega), abs_sub_comm]; refine le_trans ?_ (le_abs_self _); push_cast; unfold h0 at e0; linarith
    · refine ⟨by unfold Lr Rr; linarith, fun u hu => ?_⟩
      obtain ⟨g1, g2, _, _⟩ := chord_h t0 t1 hu
      exact ⟨g1, g2⟩
  · rw [hw]
    unfold h0 at e0 e1
    rcases ha with ha | ha
    · have : (β : ℝ) + 3 ≤ a := by exact_mod_cast (show β + 3 ≤ a by omega)
      refine le_trans ?_ (le_abs_self _); linarith
    · have : (a : ℝ) + 3 ≤ β := by exact_mod_cast (show a + 3 ≤ β by omega)
      rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith
end

end SquareCover.Sound

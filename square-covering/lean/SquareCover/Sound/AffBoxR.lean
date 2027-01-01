import SquareCover.Sound.AffBox
namespace SquareCover.Sound

open MeasureTheory Set Real Aff

set_option maxHeartbeats 6000000 in
/-- **Leaf of the second-order checker, tilts `≥ 1/16`.** -/
theorem boxR_sound {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} (hW : 0 < W) (hT : PackAff T M W lim l) {x y w v ta tb : ℕ}
    (_h1 : w ≤ x) (_h2 : v ≤ y) (e1 : x + w ≤ 2097152) (e2 : y + v ≤ 2097152) (e3 : 65536 ≤ ta) (e4 : tb ≤ 442368) (h3 : ta ≤ tb)
    (h5 : (ta + tb) % 2 = 0) (h : Aff.boxR T x y w v ta tb = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → GoodW M W lim X Y τ := by
  unfold Aff.boxR at h
  simp only [aforce_eq] at h
  obtain ⟨tm, htm⟩ : ∃ tm, tm = (ta + tb) / 2 := ⟨_, rfl⟩
  rw [← htm] at h
  have tmr : (tm : ℝ) = ((ta : ℝ) + tb) / 2 := by
    have : 2 * tm = ta + tb := by omega
    have : (2 * tm : ℝ) = ta + tb := by exact_mod_cast this
    linarith
  have sqb : ∀ t : ℕ, t ≤ 442368 → t * t < 1099511627776 := fun t ht => (Nat.mul_le_mul ht ht).trans_lt (by norm_num)
  have cN : ∀ t : ℕ, t ≤ 442368 → ((1099511627776 - t * t : ℕ) : ℝ) = 1099511627776 - t * t := fun t ht => by
    rw [Nat.cast_sub (sqb t ht).le]; push_cast; ring
  have ta0 : 0 < ta := by omega
  have tm0 : 0 < tm := by omega
  have tm1 : tm ≤ 442368 := by omega
  have ta1 : ta ≤ 442368 := by omega
  obtain ⟨B1, B2, B3, B4⟩ := bent4 ta0 (show tb < 1048576 by omega)
  obtain ⟨E1, h, F1⟩ := enc_fun (K := fun A1 => Aff.enc (8 * (1099511627776 - ta * ta) / ta) (8 * (1099511627776 - tb * tb) / tb) (8 * (1099511627776 - tm * tm) / tm) fun m h d => (fun B1 =>
    Aff.enc (8388608 * (1099511627776 + ta * ta) / (1099511627776 - ta * ta)) (8388608 * (1099511627776 + tb * tb) / (1099511627776 - tb * tb)) (8388608 * (1099511627776 + tm * tm) / (1099511627776 - tm * tm)) fun m h d => (fun A2 =>
    Aff.enc (35184372088832 * ta / (1099511627776 - ta * ta)) (35184372088832 * tb / (1099511627776 - tb * tb)) (35184372088832 * tm / (1099511627776 - tm * tm)) fun m h d => (fun B2 =>
      Aff.linesR T.CV T.WV Aff.MJ 1 true A1 A2 B1 B2 ⟨.ofNat y, 0, .ofNat v, 0⟩ 0 (.ofNat x) w 8 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ fun A =>
      Aff.linesR T.CH T.WH 1 Aff.MJ false A1 A2 B1 B2 ⟨.ofNat x, .ofNat w, 0, 0⟩ 0 (.ofNat y) v 8 A fun A =>
      Aff.areas T tm (.ofNat x) (.ofNat y) w v (8 * (tb - ta)) A.p0 A.n0 fun p n => Aff.final T { A with p0 := p, n0 := n }) ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩)
    h h3 B1 ta0 (by omega) tm0 (by push_cast; ring) (by push_cast; ring) (by rw [← tmr]; push_cast; ring)
  obtain ⟨E2, h, F2⟩ := enc_fun (K := fun B1 =>
    Aff.enc (8388608 * (1099511627776 + ta * ta) / (1099511627776 - ta * ta)) (8388608 * (1099511627776 + tb * tb) / (1099511627776 - tb * tb)) (8388608 * (1099511627776 + tm * tm) / (1099511627776 - tm * tm)) fun m h d => (fun A2 =>
    Aff.enc (35184372088832 * ta / (1099511627776 - ta * ta)) (35184372088832 * tb / (1099511627776 - tb * tb)) (35184372088832 * tm / (1099511627776 - tm * tm)) fun m h d => (fun B2 =>
      Aff.linesR T.CV T.WV Aff.MJ 1 true E1 A2 B1 B2 ⟨.ofNat y, 0, .ofNat v, 0⟩ 0 (.ofNat x) w 8 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ fun A =>
      Aff.linesR T.CH T.WH 1 Aff.MJ false E1 A2 B1 B2 ⟨.ofNat x, .ofNat w, 0, 0⟩ 0 (.ofNat y) v 8 A fun A =>
      Aff.areas T tm (.ofNat x) (.ofNat y) w v (8 * (tb - ta)) A.p0 A.n0 fun p n => Aff.final T { A with p0 := p, n0 := n }) ⟨m, h, d⟩) ⟨m, h, d⟩)
    h h3 B2 ta0 (by omega) tm0 (by rw [Nat.cast_mul, cN ta ta1]; push_cast; ring) (by rw [Nat.cast_mul, cN tb e4]; push_cast; ring)
      (by rw [← tmr, Nat.cast_mul, cN tm tm1]; push_cast; ring)
  obtain ⟨E3, h, F3⟩ := enc_fun (K := fun A2 =>
    Aff.enc (35184372088832 * ta / (1099511627776 - ta * ta)) (35184372088832 * tb / (1099511627776 - tb * tb)) (35184372088832 * tm / (1099511627776 - tm * tm)) fun m h d => (fun B2 =>
      Aff.linesR T.CV T.WV Aff.MJ 1 true E1 A2 E2 B2 ⟨.ofNat y, 0, .ofNat v, 0⟩ 0 (.ofNat x) w 8 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ fun A =>
      Aff.linesR T.CH T.WH 1 Aff.MJ false E1 A2 E2 B2 ⟨.ofNat x, .ofNat w, 0, 0⟩ 0 (.ofNat y) v 8 A fun A =>
      Aff.areas T tm (.ofNat x) (.ofNat y) w v (8 * (tb - ta)) A.p0 A.n0 fun p n => Aff.final T { A with p0 := p, n0 := n }) ⟨m, h, d⟩)
    h h3 B3 (by have := sqb ta ta1; omega) (by have := sqb tb e4; omega) (by have := sqb tm tm1; omega)
      (by rw [cN ta ta1]; push_cast; ring) (by rw [cN tb e4]; push_cast; ring) (by rw [← tmr, cN tm tm1]; push_cast; ring)
  obtain ⟨E4, h, F4⟩ := enc_fun (K := fun B2 =>
      Aff.linesR T.CV T.WV Aff.MJ 1 true E1 E3 E2 B2 ⟨.ofNat y, 0, .ofNat v, 0⟩ 0 (.ofNat x) w 8 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ fun A =>
      Aff.linesR T.CH T.WH 1 Aff.MJ false E1 E3 E2 B2 ⟨.ofNat x, .ofNat w, 0, 0⟩ 0 (.ofNat y) v 8 A fun A =>
      Aff.areas T tm (.ofNat x) (.ofNat y) w v (8 * (tb - ta)) A.p0 A.n0 fun p n => Aff.final T { A with p0 := p, n0 := n })
    h h3 B4 (by have := sqb ta ta1; omega) (by have := sqb tb e4; omega) (by have := sqb tm tm1; omega)
      (by rw [cN ta ta1]; push_cast; ring) (by rw [cN tb e4]; push_cast; ring) (by rw [← tmr, cN tm tm1]; push_cast; ring)
  obtain ⟨A1, h, D1, O1⟩ := linesR_sound hT.tv 8 _ 0 0 h zero_Bd (by norm_num) (by norm_num)
  obtain ⟨A2, h, D2, O2⟩ := linesR_sound hT.th 8 _ _ _ h D1 (by norm_num) (by norm_num)
  obtain ⟨p', n', q, q', eu, ev, h, D3, dv, ⟨u1, u2, _, _⟩, ar⟩ := areas_sound h tm0 (by omega) hT.cells D2.o (by norm_num)
  intro X Y τ hX hY hτ r hr gx hgx gy hgy
  obtain ⟨ξ, hξ, eX⟩ := in_unit hX
  obtain ⟨η, hη, eY⟩ := in_unit hY
  -- the tilt inside the interval
  obtain ⟨t, ht, eT⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ τ = ((ta : ℝ) + tb) / 2 + ((tb : ℝ) - ta) / 2 * t := by
    rcases h3.eq_or_lt with g | g
    · refine ⟨0, by norm_num, ?_⟩
      subst g; linarith [hτ.1, hτ.2]
    · have : (0 : ℝ) < tb - ta := sub_pos.2 (Nat.cast_lt.2 g)
      refine ⟨(2 * τ - (ta + tb)) / (tb - ta), ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos this, div_le_one this, abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  have hq : Cube ξ η t := ⟨hξ, hη, ht⟩
  have F1 := F1 t ht
  have F2 := F2 t ht
  have F3 := F3 t ht
  have F4 := F4 t ht
  rw [← eT] at F1 F2 F3 F4
  obtain ⟨c, hc⟩ : ∃ c, c = cos (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sin (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  have cs1 : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; exact cos_sq_add_sin_sq _
  have τ0 : 0 < τ := lt_of_lt_of_le (by exact_mod_cast ta0) hτ.1
  have τ1 : τ * τ < 1099511627776 := by
    have : τ ≤ 442368 := hτ.2.trans (by exact_mod_cast e4)
    nlinarith
  have pm : 0 < 1099511627776 - τ * τ := by linarith
  have ec : c = (1099511627776 - τ * τ) / (1099511627776 + τ * τ) := by
    rw [hc, cos_ang, div_eq_div_iff (by positivity) (by positivity)]; ring
  have es : s = 2097152 * τ / (1099511627776 + τ * τ) := by
    rw [hs, sin_ang, div_eq_div_iff (by positivity) (by positivity)]; ring
  have c0 : 0 < c := by rw [ec]; positivity
  have s0 : 0 < s := by rw [es]; positivity
  have G1 : 4 * (1099511627776 + τ * τ) / τ = 8388608 / s := by rw [es]; field_simp; norm_num
  have G2 : 8 * (1099511627776 - τ * τ) / τ = c / s * 16777216 := by rw [es, ec]; field_simp; ring
  have G3 : 8388608 * (1099511627776 + τ * τ) / (1099511627776 - τ * τ) = 8388608 / c := by rw [ec]; field_simp
  have G4 : 35184372088832 * τ / (1099511627776 - τ * τ) = s / c * 16777216 := by rw [es, ec]; field_simp; norm_num
  rw [G1] at F1
  rw [G2] at F2
  rw [G3] at F3
  rw [G4] at F4
  have nY : Near ⟨.ofNat y, 0, .ofNat v, 0⟩ 0 ξ η t Y := by
    unfold Near Fm.ev; rw [eY]; simp only [Int.ofNat_eq_natCast]; push_cast; ring_nf; norm_num
  have nX : Near ⟨.ofNat x, .ofNat w, 0, 0⟩ 0 ξ η t X := by
    unfold Near Fm.ev; rw [eX]; simp only [Int.ofNat_eq_natCast]; push_cast; ring_nf; norm_num
  have O1 := O1 ξ η t hq _ _ _ _ Y F1 F3 F2 F4 nY
  have O2 := O2 ξ η t hq _ _ _ _ X F1 F3 F2 F4 nX
  have e8 : 0 + 8 * 2 ^ 41 + 8 * 2 ^ 41 + 2 ^ 42 ≤ 2 ^ 45 + 2 ^ 43 := by norm_num
  have e8' : 0 + 8 * 2 ^ 37 + 8 * 2 ^ 37 ≤ 2 ^ 42 := by norm_num
  have fin := final_sound h hT.guard hT.limit' ⟨D3.mono e8, D2.x.mono e8', D2.y.mono e8', D2.t.mono e8'⟩ (m := idx r gx gy) (by unfold idx; omega) hq
  have hXr : 0 ≤ X ∧ X ≤ 2 ^ 22 := by
    have a := abs_le.1 (abs_in hX)
    have : (w : ℝ) ≤ x := by exact_mod_cast _h1
    have : (x : ℝ) + w ≤ 2097152 := by exact_mod_cast e1
    constructor <;> linarith [a.1, a.2]
  have hYr : 0 ≤ Y ∧ Y ≤ 2 ^ 22 := by
    have a := abs_le.1 (abs_in hY)
    have : (v : ℝ) ≤ y := by exact_mod_cast _h2
    have : (y : ℝ) + v ≤ 2097152 := by exact_mod_cast e2
    constructor <;> linarith [a.1, a.2]
  -- rectangles
  have dt : |τ - tm| ≤ ((tb : ℝ) - ta) / 2 := by rw [tmr, abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  have hθ := ang_diff dt
  have dtr : ((8 * (tb - ta) : ℕ) : ℝ) = 8 * ((tb : ℝ) - ta) := by rw [Nat.cast_mul, Nat.cast_sub h3]; norm_num
  rw [dtr] at u1 u2
  have dg : (0 : ℝ) ≤ (tb : ℝ) - ta := sub_nonneg.2 (Nat.cast_le.2 h3)
  have hθ' : |ang (τ / 2 ^ 20) - ang ((tm : ℝ) / 2 ^ 20)| ≤ 2 * ((8 * ((tb : ℝ) - ta) + 3) / 2 ^ 24) := hθ.trans (by
    have : 2 * (16 * (((tb : ℝ) - ta) / 2) / 2 ^ 24) = 2 * ((8 * ((tb : ℝ) - ta)) / 2 ^ 24) := by ring
    rw [this]; gcongr; linarith)
  have tmp : (0 : ℝ) < tm := by exact_mod_cast tm0
  have tmq : (tm : ℝ) * tm < 1099511627776 := by exact_mod_cast sqb tm tm1
  have cm0 : 0 ≤ cos (ang ((tm : ℝ) / 2 ^ 20)) := by
    rw [cos_ang]
    refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
    rw [div_pow, div_le_one (by positivity)]; nlinarith
  have sm0 : 0 ≤ sin (ang ((tm : ℝ) / 2 ^ 20)) := by rw [sin_ang]; positivity
  have dx : |(X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4).1 - ((((Int.ofNat x : ℤ) : ℝ) / 2 ^ 24 + 4, ((Int.ofNat y : ℤ) : ℝ) / 2 ^ 24 + 4) : ℝ × ℝ).1| ≤ w / 2 ^ 24 := by
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [show X / 2 ^ 24 + 4 - ((x : ℝ) / 2 ^ 24 + 4) = (X - x) / 2 ^ 24 by ring, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 24 by positivity)]
    exact div_le_div_of_nonneg_right (abs_in hX) (by positivity)
  have dy : |(X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4).2 - ((((Int.ofNat x : ℤ) : ℝ) / 2 ^ 24 + 4, ((Int.ofNat y : ℤ) : ℝ) / 2 ^ 24 + 4) : ℝ × ℝ).2| ≤ v / 2 ^ 24 := by
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [show Y / 2 ^ 24 + 4 - ((y : ℝ) / 2 ^ 24 + 4) = (Y - y) / 2 ^ 24 by ring, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 24 by positivity)]
    exact div_le_div_of_nonneg_right (abs_in hY) (by positivity)
  have ea : (8 * ((tb : ℝ) - ta) + 3) / 2 ^ 24 + cos (ang ((tm : ℝ) / 2 ^ 20)) * (w / 2 ^ 24) + sin (ang ((tm : ℝ) / 2 ^ 20)) * (v / 2 ^ 24) ≤ eu / 2 ^ 24 := by
    have := div_le_div_of_nonneg_right u1 (show (0 : ℝ) ≤ 2 ^ 24 by positivity)
    refine le_trans (le_of_eq ?_) this; ring
  have eb : (8 * ((tb : ℝ) - ta) + 3) / 2 ^ 24 + sin (ang ((tm : ℝ) / 2 ^ 20)) * (w / 2 ^ 24) + cos (ang ((tm : ℝ) / 2 ^ 20)) * (v / 2 ^ 24) ≤ ev / 2 ^ 24 := by
    have := div_le_div_of_nonneg_right u2 (show (0 : ℝ) ≤ 2 ^ 24 by positivity)
    refine le_trans (le_of_eq ?_) this; ring
  have sp := outer_sub hθ' dx dy cm0 sm0 ea eb
  have sm := inner_sub hθ' (by positivity) dx dy cm0 sm0 ea eb
  have L1 := @leaf_mass T M W lim l hW hT r gx gy hr hgx hgy _ _ _ _ _ _ _ _ O1 O2 (fun m => by simp [Acc.val]) p' n' q q' dv
  have L2 := @L1
  have L4 := @L2 fin X Y (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20))) (cos_sq_add_sin_sq (ang (τ / 2 ^ 20)))
  have L5 := @L4 hXr hYr
  have L6 := @L5 _ _ (rectC_fin (cos_sq_add_sin_sq _) _ _ _) sp sm
  have L7 := L6 ar
  have L8 := L7 (by
    intro i _ y' hy
    obtain ⟨a, b⟩ := hy
    rw [eX] at a b
    rw [← hc, ← hs] at a b
    refine condR_of c0 s0 ?_ ?_
    · unfold vc at b; rw [abs_lt] at b ⊢
      simp only [Bool.cond_true, Int.ofNat_eq_natCast, Int.cast_natCast] at b ⊢
      constructor <;> linarith [b.1, b.2]
    · unfold uc at a; rw [abs_lt] at a ⊢
      simp only [Bool.cond_true, Int.ofNat_eq_natCast, Int.cast_natCast] at a ⊢
      constructor <;> linarith [a.1, a.2]) (by
    intro i _ y' hy
    obtain ⟨a, b⟩ := hy
    rw [eY] at a b
    rw [← hc, ← hs] at a b
    refine condR_of c0 s0 ?_ ?_
    · unfold uc at a; rw [abs_lt] at a ⊢
      simp only [Bool.cond_false, Int.ofNat_eq_natCast, Int.cast_natCast] at a ⊢
      constructor <;> linarith [a.1, a.2]
    · unfold vc at b; rw [abs_lt] at b ⊢
      simp only [Bool.cond_false, Int.ofNat_eq_natCast, Int.cast_natCast] at b ⊢
      constructor <;> linarith [b.1, b.2])
  convert L8 using 2

end SquareCover.Sound

import SquareCover.Sound.AffSmall

/-! Soundness of `boxS` (tilts `≤ 1/16`). -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

/-- Offsets for which the small-tilt leaf is right without the near-line coordinate: distance `> (9/16) sin θ` from both lines. -/
def Far (near : Bool) (x τ : ℝ) : Prop :=
  near = true ∨ (9437184 * sin (ang (τ / 2 ^ 20)) < x ∧ x < 4194304 - 9437184 * sin (ang (τ / 2 ^ 20)))

/-- `sin θ` in terms of `τ`. -/
theorem sin_tau (τ : ℝ) : sin (ang (τ / 2 ^ 20)) = 2097152 * τ / (1099511627776 + τ * τ) := by
  rw [sin_ang, div_eq_div_iff (by positivity) (by nlinarith [mul_self_nonneg τ])]; ring

theorem cos_tau (τ : ℝ) : cos (ang (τ / 2 ^ 20)) = (1099511627776 - τ * τ) / (1099511627776 + τ * τ) := by
  rw [cos_ang, div_eq_div_iff (by positivity) (by nlinarith [mul_self_nonneg τ])]; ring

theorem vac_sound {near : Bool} {ta c w : ℕ} {X τ : ℝ} (h : Aff.vac near (35184372088832 * ta / (1099511627776 + ta * ta)) c w = true)
    (hX : In c w X) (h1 : (ta : ℝ) ≤ τ) (h2 : τ ≤ 65536) (hf : Far near X τ) : False := by
  cases near with
  | true => simp [Aff.vac] at h
  | false =>
    obtain ⟨f1, f2⟩ := hf.resolve_left (by simp)
    have hx := abs_le.1 (abs_in hX)
    obtain ⟨sa, hsa⟩ : ∃ sa, sa = 35184372088832 * ta / (1099511627776 + ta * ta) := ⟨_, rfl⟩
    rw [← hsa] at h
    have a0 : (0 : ℝ) ≤ ta := Nat.cast_nonneg _
    have mono : 2097152 * (ta : ℝ) / (1099511627776 + ta * ta) ≤ 2097152 * τ / (1099511627776 + τ * τ) := by
      have t0 : 0 ≤ τ := a0.trans h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have p : (ta : ℝ) * τ ≤ 65536 * 65536 := mul_le_mul (h1.trans h2) h2 (a0.trans h1) (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 1099511627776 - ta * τ by linarith)]
    have k : (sa : ℝ) ≤ 16777216 * sin (ang (τ / 2 ^ 20)) := by
      rw [sin_tau, hsa]
      refine (Nat.cast_div_le).trans ?_
      push_cast
      have e : (35184372088832 : ℝ) * ta / (1099511627776 + ta * ta) = 16777216 * (2097152 * (ta : ℝ) / (1099511627776 + ta * ta)) := by ring
      rw [e]; linarith
    simp only [Aff.vac, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with h | h
    · have h : (16 * ((c : ℝ) + w)) ≤ 9 * sa := by exact_mod_cast h
      linarith [hx.2]
    · have h : (16 * ((4194304 : ℝ) + w)) ≤ 9 * sa + 16 * c := by exact_mod_cast h
      linarith [hx.1]

set_option maxHeartbeats 6000000 in
/-- **Leaf of the second-order checker, tilts `≤ 1/16`.** -/
theorem boxS_sound {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} (hW : 0 < W) (hT : PackAff T M W lim l) (kx ky : Bool)
    {x y w v ta tb : ℕ} (_h1 : w ≤ x) (_h2 : v ≤ y) (e1 : x + w ≤ cond kx 9437184 4194304) (e2 : y + v ≤ cond ky 9437184 4194304)
    (e4 : tb ≤ 65536) (h3 : ta ≤ tb) (h5 : (ta + tb) % 2 = 0) (h6 : 0 < tb) (h : Aff.boxS T kx ky x y w v ta tb = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → Far kx X τ → Far ky Y τ → GoodW M W lim (scaled kx X τ) (scaled ky Y τ) τ := by
  unfold Aff.boxS at h
  simp only [aforce_eq] at h
  obtain ⟨tm, htm⟩ : ∃ tm, tm = (ta + tb) / 2 := ⟨_, rfl⟩
  rw [← htm] at h
  intro X Y τ hX hY hτ fX fY
  have τ1 : τ ≤ 65536 := hτ.2.trans (by exact_mod_cast e4)
  split at h
  · rename_i hv
    rw [Bool.or_eq_true] at hv
    exact (hv.elim (fun g => vac_sound g hX hτ.1 τ1 fX) fun g => vac_sound g hY hτ.1 τ1 fY).elim
  have tmr : (tm : ℝ) = ((ta : ℝ) + tb) / 2 := by
    have : 2 * tm = ta + tb := by omega
    have : (2 * tm : ℝ) = ta + tb := by exact_mod_cast this
    linarith
  have sqb : ∀ t : ℕ, t ≤ 65536 → t * t < 1099511627776 := fun t ht => (Nat.mul_le_mul ht ht).trans_lt (by norm_num)
  have cN : ∀ t : ℕ, t ≤ 65536 → ((1099511627776 - t * t : ℕ) : ℝ) = 1099511627776 - t * t := fun t ht => by
    rw [Nat.cast_sub (sqb t ht).le]; push_cast; ring
  have pN : ∀ t : ℕ, t ≤ 65536 → 0 < 1099511627776 - t * t := fun t ht => Nat.sub_pos_of_lt (sqb t ht)
  have tm0 : 0 < tm := by omega
  have tm1 : tm ≤ 65536 := by omega
  have ta1 : ta ≤ 65536 := by omega
  obtain ⟨B1, B2, B3, B4, B5⟩ := bent5 (ta := ta) e4
  let R : En → En → En → En → En → Bool := fun Sn Cc A2 B2 K =>
    Aff.crd kx true Sn x w fun X rx => Aff.crd ky false Sn y v fun Y ry =>
    Aff.lin1 T true kx A2 B2 K Cc (4 * (ta + tb)) (4 * (tb - ta)) Y ry x w ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ fun A =>
    Aff.lin1 T false ky A2 B2 K Cc (4 * (ta + tb)) (4 * (tb - ta)) X rx y v A fun A =>
    Aff.areas T tm X.a Y.a (X.S + rx) (Y.S + ry) (8 * (tb - ta)) A.p0 A.n0 fun p n => Aff.final T { A with p0 := p, n0 := n }
  obtain ⟨E1, h, F1⟩ := enc_fun (K := fun Sn => Aff.enc (16777216 * (1099511627776 - ta * ta) / (1099511627776 + ta * ta)) (16777216 * (1099511627776 - tb * tb) / (1099511627776 + tb * tb)) (16777216 * (1099511627776 - tm * tm) / (1099511627776 + tm * tm)) fun m h d => (fun Cc =>
    Aff.enc (8388608 * (1099511627776 + ta * ta) / (1099511627776 - ta * ta)) (8388608 * (1099511627776 + tb * tb) / (1099511627776 - tb * tb)) (8388608 * (1099511627776 + tm * tm) / (1099511627776 - tm * tm)) fun m h d => (fun A2 =>
    Aff.enc (35184372088832 * ta / (1099511627776 - ta * ta)) (35184372088832 * tb / (1099511627776 - tb * tb)) (35184372088832 * tm / (1099511627776 - tm * tm)) fun m h d => (fun B2 =>
    Aff.enc (73786976294838206464 * (ta * ta) / ((1099511627776 - ta * ta) * (1099511627776 + ta * ta))) (73786976294838206464 * (tb * tb) / ((1099511627776 - tb * tb) * (1099511627776 + tb * tb))) (73786976294838206464 * (tm * tm) / ((1099511627776 - tm * tm) * (1099511627776 + tm * tm))) fun m h d => (fun K => R Sn Cc A2 B2 K)
    ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩)
    h h3 B1 (by omega) (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by rw [← tmr]; push_cast; ring)
  obtain ⟨E2, h, F2⟩ := enc_fun (K := fun Cc =>
    Aff.enc (8388608 * (1099511627776 + ta * ta) / (1099511627776 - ta * ta)) (8388608 * (1099511627776 + tb * tb) / (1099511627776 - tb * tb)) (8388608 * (1099511627776 + tm * tm) / (1099511627776 - tm * tm)) fun m h d => (fun A2 =>
    Aff.enc (35184372088832 * ta / (1099511627776 - ta * ta)) (35184372088832 * tb / (1099511627776 - tb * tb)) (35184372088832 * tm / (1099511627776 - tm * tm)) fun m h d => (fun B2 =>
    Aff.enc (73786976294838206464 * (ta * ta) / ((1099511627776 - ta * ta) * (1099511627776 + ta * ta))) (73786976294838206464 * (tb * tb) / ((1099511627776 - tb * tb) * (1099511627776 + tb * tb))) (73786976294838206464 * (tm * tm) / ((1099511627776 - tm * tm) * (1099511627776 + tm * tm))) fun m h d => (fun K => R E1 Cc A2 B2 K)
    ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩)
    h h3 B2 (by omega) (by omega) (by omega) (by rw [Nat.cast_mul, cN ta ta1]; push_cast; ring) (by rw [Nat.cast_mul, cN tb e4]; push_cast; ring)
      (by rw [← tmr, Nat.cast_mul, cN tm tm1]; push_cast; ring)
  obtain ⟨E3, h, F3⟩ := enc_fun (K := fun A2 =>
    Aff.enc (35184372088832 * ta / (1099511627776 - ta * ta)) (35184372088832 * tb / (1099511627776 - tb * tb)) (35184372088832 * tm / (1099511627776 - tm * tm)) fun m h d => (fun B2 =>
    Aff.enc (73786976294838206464 * (ta * ta) / ((1099511627776 - ta * ta) * (1099511627776 + ta * ta))) (73786976294838206464 * (tb * tb) / ((1099511627776 - tb * tb) * (1099511627776 + tb * tb))) (73786976294838206464 * (tm * tm) / ((1099511627776 - tm * tm) * (1099511627776 + tm * tm))) fun m h d => (fun K => R E1 E2 A2 B2 K)
    ⟨m, h, d⟩) ⟨m, h, d⟩)
    h h3 B3 (pN _ ta1) (pN _ e4) (pN _ tm1)
      (by rw [cN ta ta1]; push_cast; ring) (by rw [cN tb e4]; push_cast; ring) (by rw [← tmr, cN tm tm1]; push_cast; ring)
  obtain ⟨E4, h, F4⟩ := enc_fun (K := fun B2 =>
    Aff.enc (73786976294838206464 * (ta * ta) / ((1099511627776 - ta * ta) * (1099511627776 + ta * ta))) (73786976294838206464 * (tb * tb) / ((1099511627776 - tb * tb) * (1099511627776 + tb * tb))) (73786976294838206464 * (tm * tm) / ((1099511627776 - tm * tm) * (1099511627776 + tm * tm))) fun m h d => (fun K => R E1 E2 E3 B2 K)
    ⟨m, h, d⟩)
    h h3 B4 (pN _ ta1) (pN _ e4) (pN _ tm1)
      (by rw [cN ta ta1]; push_cast; ring) (by rw [cN tb e4]; push_cast; ring) (by rw [← tmr, cN tm tm1]; push_cast; ring)
  obtain ⟨E5, h, F5⟩ := enc_fun (K := fun K => R E1 E2 E3 E4 K)
    h h3 B5 (Nat.mul_pos (pN _ ta1) (by omega)) (Nat.mul_pos (pN _ e4) (by omega)) (Nat.mul_pos (pN _ tm1) (by omega))
      (by rw [Nat.cast_mul (1099511627776 - ta * ta), cN ta ta1]; push_cast; ring) (by rw [Nat.cast_mul (1099511627776 - tb * tb), cN tb e4]; push_cast; ring)
      (by rw [← tmr, Nat.cast_mul (1099511627776 - tm * tm), cN tm tm1]; push_cast; ring)
  obtain ⟨fx, rx, h, C1⟩ := crd_sound h
  obtain ⟨fy, ry, h, C2⟩ := crd_sound h
  rw [lin1_eq] at h
  obtain ⟨A1, h, D1, O1⟩ := linG_sound (C := T.CV) (W := T.WV) hT.tv h zero_Bd (by norm_num) (by norm_num)
  rw [lin1_eq] at h
  obtain ⟨A2, h, D2, O2⟩ := linG_sound (C := T.CH) (W := T.WH) hT.th h D1 (by norm_num) (by norm_num)
  obtain ⟨p', n', q, q', eu, ev, h, D3, dv, ⟨u1, u2, _, _⟩, ar⟩ := areas_sound h tm0 (by omega) hT.cells D2.o (by norm_num)
  intro r hr gx hgx gy hgy
  obtain ⟨ξ, hξ, eX⟩ := in_unit hX
  obtain ⟨η, hη, eY⟩ := in_unit hY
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
  have F5 := F5 t ht
  rw [← eT] at F1 F2 F3 F4 F5
  obtain ⟨c, hc⟩ : ∃ c, c = cos (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sin (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  have cs1 : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; exact cos_sq_add_sin_sq _
  have τ0 : 0 ≤ τ := (Nat.cast_nonneg _).trans hτ.1
  have τ2 : τ * τ < 1099511627776 := by nlinarith
  have pm : 0 < 1099511627776 - τ * τ := by linarith
  have pp : 0 < 1099511627776 + τ * τ := by positivity
  have ec : c = (1099511627776 - τ * τ) / (1099511627776 + τ * τ) := by rw [hc, cos_tau]
  have es : s = 2097152 * τ / (1099511627776 + τ * τ) := by rw [hs, sin_tau]
  have c0 : 0 < c := by rw [ec]; positivity
  have s0 : 0 ≤ s := by rw [es]; positivity
  have s1 : s ≤ 1 / 8 := by rw [es, div_le_iff₀ pp]; nlinarith
  have G1 : 35184372088832 * τ / (1099511627776 + τ * τ) = s * 16777216 := by rw [es]; ring
  have G2 : 16777216 * (1099511627776 - τ * τ) / (1099511627776 + τ * τ) = c * 16777216 := by rw [ec]; ring
  have G3 : 8388608 * (1099511627776 + τ * τ) / (1099511627776 - τ * τ) = 8388608 / c := by rw [ec]; field_simp
  have G4 : 35184372088832 * τ / (1099511627776 - τ * τ) = s / c * 16777216 := by rw [es, ec]; field_simp; ring
  have G5 : 73786976294838206464 * (τ * τ) / ((1099511627776 - τ * τ) * (1099511627776 + τ * τ)) = s * s / c * 16777216 := by rw [es, ec]; field_simp; ring
  rw [G1] at F1
  rw [G2] at F2
  rw [G3] at F3
  rw [G4] at F4
  rw [G5] at F5
  have hth : (((4 * (ta + tb) : ℕ) : ℝ) + ((4 * (tb - ta) : ℕ) : ℝ) * t) * s = 8388608 * (1 - c) := by
    have : (((4 * (ta + tb) : ℕ) : ℝ) + ((4 * (tb - ta) : ℕ) : ℝ) * t) = 8 * τ := by
      rw [eT, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3]; push_cast; ring
    rw [this, es, ec]; field_simp; ring
  have C1 := C1 ξ η t s hq F1
  have C2 := C2 ξ η t s hq F1
  simp only [Bool.cond_true] at C1
  simp only [Bool.cond_false] at C2
  have lo : ∀ {a b : ℕ} {Z : ℝ}, b ≤ a → In a b Z → 0 ≤ Z := fun {a b Z} g hZ => by
    have a := abs_le.1 (abs_in hZ)
    have : (b : ℝ) ≤ _ := Nat.cast_le.2 g
    linarith [a.1]
  have up : ∀ {a b e : ℕ} {Z : ℝ}, a + b ≤ e → In a b Z → Z ≤ e := fun {a b e Z} g hZ => by
    have a := abs_le.1 (abs_in hZ)
    have : ((_ + b : ℕ) : ℝ) ≤ e := Nat.cast_le.2 g
    push_cast at this; linarith [a.2]
  have rng : ∀ (near : Bool) (a b : ℕ) (Z : ℝ), b ≤ a → a + b ≤ cond near 9437184 4194304 → In a b Z → Far near Z τ →
      Rng near s Z ∧ 0 ≤ cond near s 1 * Z ∧ cond near s 1 * Z ≤ 2 ^ 22 := by
    intro near a b Z g1 g2 hZ hf
    have z0 := lo g1 hZ
    have z1 := up g2 hZ
    cases near with
    | true =>
      simp only [Bool.cond_true] at z1 ⊢
      have z1 : Z ≤ 9437184 := by exact_mod_cast z1
      refine ⟨⟨z0, z1⟩, mul_nonneg s0 z0, ?_⟩
      have := mul_le_mul s1 z1 z0 (by norm_num)
      linarith
    | false =>
      simp only [Bool.cond_false, one_mul] at z1 ⊢
      have z1 : Z ≤ 4194304 := by exact_mod_cast z1
      obtain ⟨f1, f2⟩ := hf.resolve_left (by simp)
      rw [← hs] at f1 f2
      exact ⟨⟨f1, f2⟩, z0, by linarith⟩
  obtain ⟨R1, hXr⟩ := rng _ _ _ _ _h1 e1 hX fX
  obtain ⟨R2, hYr⟩ := rng _ _ _ _ _h2 e2 hY fY
  have O1 := O1 ξ η t hq c s _ c0 s0 s1 cs1 F3 F4 F5 F2 hth C2 (by simp only [Bool.cond_true]; rw [← eX]; exact R1)
  have O2 := O2 ξ η t hq c s _ c0 s0 s1 cs1 F3 F4 F5 F2 hth C1 (by simp only [Bool.cond_false]; rw [← eY]; exact R2)
  simp only [Bool.cond_true] at O1
  simp only [Bool.cond_false] at O2
  rw [← eX] at O1 O2 C1
  rw [← eY] at O1 O2 C2
  have sX : ∀ (near : Bool) (Z : ℝ), scaled near Z τ = cond near s 1 * Z := fun near Z => by
    unfold scaled; rw [← hs]; cases near <;> simp [mul_comm]
  rw [sX, sX]
  obtain ⟨X', hX'⟩ : ∃ X', X' = cond kx s 1 * X := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = cond ky s 1 * Y := ⟨_, rfl⟩
  rw [← hX'] at hXr C1 O1 O2 ⊢
  rw [← hY'] at hYr C2 O1 O2 ⊢
  have e8 : 0 + 5 * 2 ^ 41 + 5 * 2 ^ 41 + 2 ^ 42 ≤ 2 ^ 45 + 2 ^ 43 := by norm_num
  have e8' : 0 + 5 * 2 ^ 37 + 5 * 2 ^ 37 ≤ 2 ^ 42 := by norm_num
  have fin := final_sound h hT.guard hT.limit' ⟨D3.mono e8, D2.x.mono e8', D2.y.mono e8', D2.t.mono e8'⟩ (m := idx r gx gy) (by unfold idx; omega) hq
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
    rw [cos_tau]; exact div_nonneg (sub_nonneg.2 tmq.le) (by positivity)
  have sm0 : 0 ≤ sin (ang ((tm : ℝ) / 2 ^ 20)) := by rw [sin_tau]; positivity
  have dx : |(X' / 2 ^ 24 + 4, Y' / 2 ^ 24 + 4).1 - (((fx.a : ℝ) / 2 ^ 24 + 4, (fy.a : ℝ) / 2 ^ 24 + 4) : ℝ × ℝ).1| ≤ ((fx.S + rx : ℕ) : ℝ) / 2 ^ 24 := by
    simp only
    rw [show X' / 2 ^ 24 + 4 - ((fx.a : ℝ) / 2 ^ 24 + 4) = (X' - fx.a) / 2 ^ 24 by ring, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 24 by positivity)]
    exact div_le_div_of_nonneg_right (C1.off hq) (by positivity)
  have dy : |(X' / 2 ^ 24 + 4, Y' / 2 ^ 24 + 4).2 - (((fx.a : ℝ) / 2 ^ 24 + 4, (fy.a : ℝ) / 2 ^ 24 + 4) : ℝ × ℝ).2| ≤ ((fy.S + ry : ℕ) : ℝ) / 2 ^ 24 := by
    simp only
    rw [show Y' / 2 ^ 24 + 4 - ((fy.a : ℝ) / 2 ^ 24 + 4) = (Y' - fy.a) / 2 ^ 24 by ring, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 24 by positivity)]
    exact div_le_div_of_nonneg_right (C2.off hq) (by positivity)
  have ea : (8 * ((tb : ℝ) - ta) + 3) / 2 ^ 24 + cos (ang ((tm : ℝ) / 2 ^ 20)) * (((fx.S + rx : ℕ) : ℝ) / 2 ^ 24) + sin (ang ((tm : ℝ) / 2 ^ 20)) * (((fy.S + ry : ℕ) : ℝ) / 2 ^ 24) ≤ eu / 2 ^ 24 := by
    have := div_le_div_of_nonneg_right u1 (show (0 : ℝ) ≤ 2 ^ 24 by positivity)
    refine le_trans (le_of_eq ?_) this; ring
  have eb : (8 * ((tb : ℝ) - ta) + 3) / 2 ^ 24 + sin (ang ((tm : ℝ) / 2 ^ 20)) * (((fx.S + rx : ℕ) : ℝ) / 2 ^ 24) + cos (ang ((tm : ℝ) / 2 ^ 20)) * (((fy.S + ry : ℕ) : ℝ) / 2 ^ 24) ≤ ev / 2 ^ 24 := by
    have := div_le_div_of_nonneg_right u2 (show (0 : ℝ) ≤ 2 ^ 24 by positivity)
    refine le_trans (le_of_eq ?_) this; ring
  have sp := outer_sub hθ' dx dy cm0 sm0 ea eb
  have sm := inner_sub hθ' (by positivity) dx dy cm0 sm0 ea eb
  have L1 := @leaf_mass T M W lim l hW hT r gx gy hr hgx hgy _ _ _ _ _ _ _ _ O1 O2 (fun m => by simp [Acc.val]) p' n' q q' dv
  have L4 := @L1 fin X' Y' (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20))) (cos_sq_add_sin_sq (ang (τ / 2 ^ 20)))
  have L5 := @L4 hXr hYr
  have L6 := @L5 _ _ (rectC_fin (cos_sq_add_sin_sq _) _ _ _) sp sm
  have L7 := L6 ar
  have L8 := L7 (by
    intro i _ y' hy
    obtain ⟨a, b⟩ := hy
    rw [← hc, ← hs] at a b
    refine ⟨?_, ?_⟩
    · unfold vc at b; rw [abs_lt] at b ⊢
      simp only [Bool.cond_true] at b ⊢
      constructor <;> linarith [b.1, b.2]
    · unfold uc at a; rw [abs_lt] at a ⊢
      simp only [Bool.cond_true] at a ⊢
      constructor <;> linarith [a.1, a.2]) (by
    intro i _ y' hy
    obtain ⟨a, b⟩ := hy
    rw [← hc, ← hs] at a b
    refine ⟨?_, ?_⟩
    · unfold uc at a; rw [abs_lt] at a ⊢
      simp only [Bool.cond_false] at a ⊢
      constructor <;> linarith [a.1, a.2]
    · unfold vc at b; rw [abs_lt] at b ⊢
      simp only [Bool.cond_false] at b ⊢
      constructor <;> linarith [b.1, b.2])
  convert L8 using 2

end SquareCover.Sound

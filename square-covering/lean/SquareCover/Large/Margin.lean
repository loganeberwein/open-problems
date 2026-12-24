/- A version of the box checker with a margin, for (S) at tilt `θ = 0.06`.  The set-up of the
   soundness proof is that of `Sound.ineq_of_accept`. -/
import SquareCover.Large.Sound

namespace SquareCover.Large
open MeasureTheory Set SquareCover SquareCover.Geo
set_option maxHeartbeats 2000000 in

/-- `accept` for (S), requiring `T + 11/20000 ≤ A_b + E_b`. -/
def acceptM (t x y dt dx dy : Int) : Bool :=
  let M := D * D + t * t
  let C := D * D - t * t
  let S := 2 * t * D
  let rot := cdiv (2 * dt * (dx + dy)) D
  let m1 := dt + cdiv (dx * C + dy * S) M + rot
  let m2 := dt + cdiv (dx * S + dy * C) M + rot
  let a := Q2 + m1
  let b := Q2 + m2
  let am := Q2 - m1
  let bm := Q2 - m2
  let ex := cdiv (a * C + b * S) M
  let j0 := cdiv (x - ex) D
  let j1 := fdiv (x + ex) D
  let pos : Bool := !(decide (am ≤ 0)) && !(decide (bm ≤ 0))
  let low := y * M - (am * S + bm * C)
  let p := 2 * am * S
  let q := 2 * bm * C
  let T := lines false C S M a b x y (j1 - j0 + 1).toNat j0
  pos && decide (20000 * (T * (2 * S * C * D)) + 11 * (200 * S * C * D * D)
    ≤ 20000 * rhs 100 low p q M)

def verM : Nat → Int → Int → Int → Int → Int → Int → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, t, x, y, dt, dx, dy =>
    acceptM t x y dt dx dy ||
    (if decide (dx ≤ 2 * dt) && decide (dy ≤ 2 * dt) then
      let h := Int.ediv dt 2
      decide (2 * h = dt) && verM n (t - h) x y h dx dy && verM n (t + h) x y h dx dy
    else if decide (dy ≤ dx) then
      let h := Int.ediv dx 2
      decide (2 * h = dx) && verM n t (x - h) y dt h dy && verM n t (x + h) y dt h dy
    else
      let h := Int.ediv dy 2
      decide (2 * h = dy) && verM n t x (y - h) dt dx h && verM n t x (y + h) dt dx h)

/-! Gluing lemmas, so that a large box can be checked in pieces. -/

theorem verM_t {n : ℕ} {t x y dt dx dy h : Int} (e : 2 * h = dt)
    (c : (decide (dx ≤ 2 * dt) && decide (dy ≤ 2 * dt)) = true)
    (a : verM n (t - h) x y h dx dy = true) (b : verM n (t + h) x y h dx dy = true) :
    verM (n + 1) t x y dt dx dy = true := by
  have eh : Int.ediv dt 2 = h := by show dt / 2 = h; omega
  simp only [verM, c, ↓reduceIte, eh, e, a, b, decide_true, Bool.and_self, Bool.or_true]

theorem verM_x {n : ℕ} {t x y dt dx dy h : Int} (e : 2 * h = dx)
    (c : (!(decide (dx ≤ 2 * dt) && decide (dy ≤ 2 * dt)) && decide (dy ≤ dx)) = true)
    (a : verM n t (x - h) y dt h dy = true) (b : verM n t (x + h) y dt h dy = true) :
    verM (n + 1) t x y dt dx dy = true := by
  have eh : Int.ediv dx 2 = h := by show dx / 2 = h; omega
  rw [Bool.and_eq_true, Bool.not_eq_true'] at c
  simp only [verM, c.1, c.2, Bool.false_eq_true, ↓reduceIte, eh, e, a, b, decide_true,
    Bool.and_self, Bool.or_true]

theorem verM_y {n : ℕ} {t x y dt dx dy h : Int} (e : 2 * h = dy)
    (c : (!(decide (dx ≤ 2 * dt) && decide (dy ≤ 2 * dt)) && !decide (dy ≤ dx)) = true)
    (a : verM n t x (y - h) dt dx h = true) (b : verM n t x (y + h) dt dx h = true) :
    verM (n + 1) t x y dt dx dy = true := by
  have eh : Int.ediv dy 2 = h := by show dy / 2 = h; omega
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at c
  simp only [verM, c.1, c.2, Bool.false_eq_true, ↓reduceIte, eh, e, a, b, decide_true,
    Bool.and_self, Bool.or_true]

/-- (S) with margin `11/20000` for every square with parameters in the box. -/
def GoodM (t x y dt dx dy : Int) : Prop :=
  ∀ τ X Y : ℝ, |τ * 4294967296 - t| ≤ dt → |X * 4294967296 - x| ≤ dx →
    |Y * 4294967296 - y| ≤ dy → ∀ J : Finset ℤ,
      (∑ j ∈ J, Gen.S Gen.lam (fun u => ((j : ℝ), u)) (openSq 1 (X, Y) (cof τ) (sof τ)))
        + 11/20000 ≤ ∫ p in openSq 1 (X, Y) (cof τ) (sof τ), fw 1 p

theorem goodM_of_accept (t x y dt dx dy : Int)
    (h : acceptM t x y dt dx dy = true) (hdt : 0 ≤ dt) (htd : dt < t) (htD : t + dt < D)
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) : GoodM t x y dt dx dy := by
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
  intro J
  simp only [acceptM, ← hM, ← hC, ← hS, ← hrot, ← hm1, ← hm2, ← ha, ← hb, ← ham,
    ← hbm, ← hex, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le] at h
  obtain ⟨⟨p1, p2⟩, hle⟩ := h
  have key := mass_le false C S M a b x y ex iC iS iM hu0 hex J (cdiv (x - ex) D)
    (fun _ _ h => h)
  simp only [Bool.false_and] at key
  have mv := massV false J
  simp only [Bool.false_and] at mv
  rw [lam_dof]
  obtain ⟨q1, q2⟩ := posPQ p1 p2
  have low := below_mono _ (fw_nn zero_le_one) (iQ 1)
  rw [fw_below (by positivity) (by positivity) hu0 q1 q2, one_mul] at low
  refine le_trans (add_le_add_left mv _) (le_trans ?_ low)
  have hle' := (Int.cast_le (R := ℝ)).2 hle
  have e2 := rhs_cast C S M am bm x y 100 iC iS iM
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hle'
  rw [e2] at hle'
  push_cast [D_cast] at hle'
  rw [show (100:ℝ)/100 = 1 by norm_num, one_mul] at hle'
  have hle'' := mul_le_mul_of_nonneg_right key (show (0:ℝ) ≤ 2 * S * C * 4294967296 by positivity)
  refine add_le_add le_rfl le_rfl |>.trans ?_
  refine le_of_mul_le_mul_left ?_ K
  have h3 := mul_le_mul_of_nonneg_left hle'' (show (0:ℝ) ≤ 20000 by norm_num)
  simp only [← hc0, ← hs0, ← hz0] at hle' h3 ⊢
  linear_combination (1/20000 : ℝ) * h3 + (1/20000 : ℝ) * hle'

theorem verM_sound : ∀ (n : ℕ) (t x y dt dx dy : Int), verM n t x y dt dx dy = true →
    0 ≤ dt → dt < t → t + dt < D → 0 ≤ dx → 0 ≤ dy → GoodM t x y dt dx dy := by
  have st : ∀ t x y dt dx dy h : Int, 2 * h = dt → GoodM (t - h) x y h dx dy →
      GoodM (t + h) x y h dx dy → GoodM t x y dt dx dy := by
    intro t x y dt dx dy h hd h1 h2 τ X Y hτ hX hY
    rcases halves _ t dt h hd hτ with k | k
    · exact h1 τ X Y k hX hY
    · exact h2 τ X Y k hX hY
  have sx : ∀ t x y dt dx dy h : Int, 2 * h = dx → GoodM t (x - h) y dt h dy →
      GoodM t (x + h) y dt h dy → GoodM t x y dt dx dy := by
    intro t x y dt dx dy h hd h1 h2 τ X Y hτ hX hY
    rcases halves _ x dx h hd hX with k | k
    · exact h1 τ X Y hτ k hY
    · exact h2 τ X Y hτ k hY
  have sy : ∀ t x y dt dx dy h : Int, 2 * h = dy → GoodM t x (y - h) dt dx h →
      GoodM t x (y + h) dt dx h → GoodM t x y dt dx dy := by
    intro t x y dt dx dy h hd h1 h2 τ X Y hτ hX hY
    rcases halves _ y dy h hd hY with k | k
    · exact h1 τ X Y hτ hX k
    · exact h2 τ X Y hτ hX k
  intro n
  induction n with
  | zero => intro t x y dt dx dy h; simp [verM] at h
  | succ n ih =>
    intro t x y dt dx dy h hdt htd htD hdx hdy
    rw [verM, Bool.or_eq_true] at h
    rcases h with h | h
    · exact goodM_of_accept t x y dt dx dy h hdt htd htD hdx hdy
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨e, a⟩, b⟩ := h
      exact st t x y dt dx dy _ e
        (ih _ _ _ _ _ _ a (by omega) (by omega) (by omega) hdx hdy)
        (ih _ _ _ _ _ _ b (by omega) (by omega) (by omega) hdx hdy)
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨e, a⟩, b⟩ := h
      exact sx t x y dt dx dy _ e
        (ih _ _ _ _ _ _ a hdt htd htD (by omega) hdy)
        (ih _ _ _ _ _ _ b hdt htd htD (by omega) hdy)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨e, a⟩, b⟩ := h
      exact sy t x y dt dx dy _ e
        (ih _ _ _ _ _ _ a hdt htd htD hdx (by omega))
        (ih _ _ _ _ _ _ b hdt htd htD hdx (by omega))

end SquareCover.Large

import SquareCover.Sound.Leaf

/-! Soundness of the leaf test for tilts `≤ 1/16`. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- The scaled coordinate of the small-tilt boxes: `u sin θ` near a grid line. -/
noncomputable def scaled (near : Bool) (u τ : ℝ) : ℝ := if near then u * sin (ang (τ / 2 ^ 20)) else u

/-- Condition on the offset in the regime that is not near a grid line: distance `≥ sin θ / 2` from both lines. -/
def Mid (near : Bool) (x τ : ℝ) : Prop :=
  near = true ∨ (2 ^ 23 * sin (ang (τ / 2 ^ 20)) ≤ x ∧ x ≤ 2 ^ 22 - 2 ^ 23 * sin (ang (τ / 2 ^ 20)))


/-- What the rounded trigonometric data must satisfy. -/
structure TlOK (T : Lines.Tl) (s c τ : ℝ) : Prop where
  sa : (T.sa : ℝ) ≤ s * 16777216
  sb : s * 16777216 ≤ T.sb
  ca : (T.ca : ℝ) ≤ c * 16777216
  cb : c * 16777216 ≤ T.cb
  ta : (T.ta : ℝ) ≤ s / c * 16777216
  tb : s / c * 16777216 ≤ T.tb
  ic : 1 / (2 * c) * 16777216 ≤ T.ic
  hb : 8 * τ ≤ T.hb
  sb' : T.sb ≤ 2097153
  cb' : T.cb ≤ 16777216
  tb' : T.tb ≤ 2105400
  ic' : T.ic ≤ 8460000
  hb' : T.hb ≤ 524288

theorem div_floor {A B : ℕ} {r : ℝ} (hB : 0 < B) (h : (A : ℝ) ≤ r * B) : ((A / B : ℕ) : ℝ) ≤ r :=
  Nat.cast_div_le.trans ((div_le_iff₀ (by exact_mod_cast hB)).2 h)

theorem le_ceil {A B : ℕ} {r : ℝ} (hB : 0 < B) (h : r * B ≤ (A : ℝ)) : r ≤ (Lines.ceil A B : ℕ) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine le_of_mul_le_mul_right (h.trans ?_) hB'
  exact_mod_cast ceil_mul_ge A hB

theorem ceil_le_of {A B m : ℕ} (hB : 0 < B) (h : A ≤ m * B) : Lines.ceil A B ≤ m := by
  have := ceil_mul_lt A hB
  by_contra hc
  have : (m + 1) * B ≤ Lines.ceil A B * B := Nat.mul_le_mul_right _ (not_le.1 hc)
  have : (m + 1) * B = m * B + B := by ring
  omega

theorem tl_ok {ta tb : ℕ} {τ : ℝ} (h1 : (ta : ℝ) ≤ τ) (h2 : τ ≤ tb) (h3 : tb ≤ 65536) :
    TlOK ⟨2097152 * ta * 16777216 / (1099511627776 + ta * ta), Lines.ceil (2097152 * tb * 16777216) (1099511627776 + tb * tb),
      (1099511627776 - tb * tb) * 16777216 / (1099511627776 + tb * tb),
      Lines.ceil ((1099511627776 - ta * ta) * 16777216) (1099511627776 + ta * ta),
      2097152 * ta * 16777216 / (1099511627776 - ta * ta), Lines.ceil (2097152 * tb * 16777216) (1099511627776 - tb * tb),
      Lines.ceil ((1099511627776 + tb * tb) * 16777216) (2 * (1099511627776 - tb * tb)), 8 * tb⟩
      (sin (ang (τ / 2 ^ 20))) (cos (ang (τ / 2 ^ 20))) τ := by
  have ha0 : (0 : ℝ) ≤ ta := Nat.cast_nonneg _
  have h0 : 0 ≤ τ := ha0.trans h1
  have hab : ta ≤ tb := by exact_mod_cast h1.trans h2
  have h3' : (tb : ℝ) ≤ 65536 := by exact_mod_cast h3
  have a2 : ta * ta ≤ 4294967296 := (Nat.mul_le_mul (hab.trans h3) (hab.trans h3)).trans (by norm_num)
  have b2 : tb * tb ≤ 4294967296 := (Nat.mul_le_mul h3 h3).trans (by norm_num)
  have q1 : (ta : ℝ) * ta ≤ τ * τ := mul_self_le_mul_self ha0 h1
  have q2 : τ * τ ≤ tb * tb := mul_self_le_mul_self h0 h2
  have q3 : (tb : ℝ) * tb ≤ 4294967296 := by exact_mod_cast b2
  have q4 : (ta : ℝ) * τ ≤ 4294967296 := by nlinarith
  have q5 : τ * tb ≤ 4294967296 := by nlinarith
  have es : sin (ang (τ / 2 ^ 20)) = 2097152 * τ / (1099511627776 + τ * τ) := by
    rw [sin_ang, div_eq_div_iff (by positivity) (by positivity)]; ring
  have ec : cos (ang (τ / 2 ^ 20)) = (1099511627776 - τ * τ) / (1099511627776 + τ * τ) := by
    rw [cos_ang, div_eq_div_iff (by positivity) (by positivity)]; ring
  have pp : 0 < 1099511627776 + τ * τ := by positivity
  have pm : 0 < 1099511627776 - τ * τ := by linarith
  have et : sin (ang (τ / 2 ^ 20)) / cos (ang (τ / 2 ^ 20)) = 2097152 * τ / (1099511627776 - τ * τ) := by
    rw [es, ec]; field_simp
  have ei : 1 / (2 * cos (ang (τ / 2 ^ 20))) = (1099511627776 + τ * τ) / (2 * (1099511627776 - τ * τ)) := by
    rw [ec]; field_simp
  have cA : ((1099511627776 - ta * ta : ℕ) : ℝ) = 1099511627776 - ta * ta := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cB : ((1099511627776 - tb * tb : ℕ) : ℝ) = 1099511627776 - tb * tb := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  constructor
  · refine div_floor (by omega) ?_
    rw [es, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ pp]; push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 1099511627776 - ta * τ by linarith)]
  · refine le_ceil (by omega) ?_
    rw [es, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ pp]; push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (show (0 : ℝ) ≤ 1099511627776 - τ * tb by linarith)]
  · refine div_floor (by omega) ?_
    rw [ec, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ pp]; push_cast [cB]
    nlinarith
  · refine le_ceil (by omega) ?_
    rw [ec, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ pp]; push_cast [cA]
    nlinarith
  · refine div_floor (by omega) ?_
    rw [et, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ pm]; push_cast [cA]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 1099511627776 + ta * τ by positivity)]
  · refine le_ceil (by omega) ?_
    rw [et, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ pm]; push_cast [cB]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (show (0 : ℝ) ≤ 1099511627776 + τ * tb by positivity)]
  · refine le_ceil (by omega) ?_
    rw [ei, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; push_cast [cB]
    nlinarith
  · push_cast; linarith
  · exact ceil_le_of (by omega) (by nlinarith)
  · exact ceil_le_of (by omega) (by omega)
  · exact ceil_le_of (by omega) (by omega)
  · exact ceil_le_of (by omega) (by omega)
  · show 8 * tb ≤ 524288
    omega

/-! ### The chords -/

theorem cond_ble_pos {a b : ℕ} (h : a ≤ b) {α : Type} (x y : α) : cond (Nat.ble a b) x y = x := by
  rw [Nat.ble_eq_true_of_le h]; rfl
theorem cond_ble_neg {a b : ℕ} (h : b < a) {α : Type} (x y : α) : cond (Nat.ble a b) x y = y := by
  have : Nat.ble a b = false := Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (not_le.2 h)
  rw [this]; rfl
theorem le_cond_max (b v : Bool) {m x : ℕ} (h : m ≤ x) (y z : ℕ) : m ≤ cond b (cond v (max x y) (max x z)) x := by
  cases b <;> cases v <;> first | exact h | exact h.trans (le_max_left _ _)
theorem cond_min_le (b v : Bool) {m x : ℕ} (h : x ≤ m) (y z : ℕ) : cond b (cond v (min x y) (min x z)) x ≤ m := by
  cases b <;> cases v <;> first | exact h | exact (min_le_left _ _).trans h


def da3 (T : Lines.Tl) (zb j : ℕ) : ℕ :=
  cond (Nat.ble (16777216 + zb) ((j + 1) * 4194304)) (67108864 + T.ta * ((j + 1) * 4194304 - (16777216 + zb)) / 16777216)
    (67108864 - Lines.ceil (T.tb * (16777216 + zb - (j + 1) * 4194304)) 16777216)
def db3 (T : Lines.Tl) (za j : ℕ) : ℕ :=
  cond (Nat.ble (16777216 + za) ((j + 1) * 4194304)) (67108864 + Lines.ceil (T.tb * ((j + 1) * 4194304 - (16777216 + za))) 16777216)
    (67108864 - T.ta * (16777216 + za - (j + 1) * 4194304) / 16777216)
def lo3a (T : Lines.Tl) (vert : Bool) (za zb j : ℕ) : ℕ := cond vert (da3 T zb j - T.ic) (134217728 - db3 T za j - T.ic)
def hi3a (T : Lines.Tl) (vert : Bool) (za zb j : ℕ) : ℕ := cond vert (db3 T za j + T.ic) (134217728 - da3 T zb j + T.ic)
def lo3 (T : Lines.Tl) (vert near : Bool) (za zb ua ub j : ℕ) : ℕ :=
  cond (near && cond vert (Nat.beq j 1) (Nat.beq j 5))
    (cond vert (max (lo3a T vert za zb j) (67108864 + T.ca * ua / 16777216 - T.hb))
      (max (lo3a T vert za zb j) (67108864 - T.hb - Lines.ceil (T.cb * ub) 16777216))) (lo3a T vert za zb j)
def hi3 (T : Lines.Tl) (vert near : Bool) (za zb ua ub j : ℕ) : ℕ :=
  cond (near && cond vert (Nat.beq j 5) (Nat.beq j 1))
    (cond vert (min (hi3a T vert za zb j) (67108864 + T.hb + Lines.ceil (T.cb * ub) 16777216))
      (min (hi3a T vert za zb j) (67108864 + T.hb - T.ca * ua / 16777216))) (hi3a T vert za zb j)
def use3 (near : Bool) (j : ℕ) : Bool := (cond near (Nat.ble 2 (j + 1)) (Nat.ble 3 (j + 1))) && Nat.ble (j + 1) 6
def sk3 (T : Lines.Tl) (vert near : Bool) (za zb ua ub j : ℕ) : Bool :=
  !use3 near j || Nat.ble (hi3 T vert near za zb ua ub j) (lo3 T vert near za zb ua ub j)

theorem chords3_eq (T : Lines.Tl) (C W mi mj : ℕ) (vert near : Bool) (za zb ua ub ya yb i : ℕ) : ∀ (pos neg : ℕ) (k : ℕ → ℕ → Bool),
    Lines.chords3 T C W mi mj vert near za zb ua ub ya yb i pos neg k =
      k (pos + ∑ j ∈ Finset.range i, if sk3 T vert near za zb ua ub j then 0 else
          Lines.below C W mi mj (j + 1) (yb + hi3 T vert near za zb ua ub j))
        (neg + ∑ j ∈ Finset.range i, if sk3 T vert near za zb ua ub j then 0 else
          Lines.below C W mi mj (j + 1) (ya + lo3 T vert near za zb ua ub j)) := by
  induction i with
  | zero => intro pos neg k; simp [Lines.chords3]
  | succ i ih =>
    intro pos neg k
    rw [Lines.chords3]
    simp only [force_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← da3.eq_1 T zb i, ← db3.eq_1 T za i, ← lo3a.eq_1 T vert za zb i,
      ← hi3a.eq_1 T vert za zb i, ← lo3.eq_1 T vert near za zb ua ub i, ← hi3.eq_1 T vert near za zb ua ub i,
      ← use3.eq_1 near i]
    have hs : sk3 T vert near za zb ua ub i = (!use3 near i || Nat.ble (hi3 T vert near za zb ua ub i) (lo3 T vert near za zb ua ub i)) := by
      rw [sk3]
    rw [hs]
    generalize lo3 T vert near za zb ua ub i = l
    generalize hi3 T vert near za zb ua ub i = h
    generalize use3 near i = b
    cases b
    · simp only [ih, Bool.not_false, Bool.true_or, ite_true, add_zero]
    · cases hb : Nat.ble h l
      · simp only [ih, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
        rw [add_assoc, add_assoc, add_comm (Lines.below _ _ _ _ _ (yb + h)), add_comm (Lines.below _ _ _ _ _ (ya + l))]
      · simp only [ih, Bool.not_true, Bool.or_true, ite_true, add_zero]

section
variable {T : Lines.Tl} {s c τ z : ℝ} {za zb j : ℕ}

theorem da3_le (h : TlOK T s c τ) (hs : 0 ≤ s / c) (h1 : z ≤ zb) (hzb : zb ≤ 4194304) (hj : 1 ≤ j) (hj' : j ≤ 5) :
    (da3 T zb j : ℝ) ≤ 67108864 + s / c * ((j + 1 : ℝ) * 4194304 - 16777216 - z) ∧ 67108864 - 2105400 ≤ da3 T zb j := by
  have ht := h.tb'
  unfold da3
  rcases lt_or_ge ((j + 1) * 4194304) (16777216 + zb) with hb' | hb'
  · rw [cond_ble_neg hb']
    have cl : Lines.ceil (T.tb * (16777216 + zb - (j + 1) * 4194304)) 16777216 ≤ T.tb :=
      ceil_le_of (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    refine ⟨?_, by omega⟩
    have key : s / c * (16777216 + z - (j + 1 : ℝ) * 4194304) ≤ (Lines.ceil (T.tb * (16777216 + zb - (j + 1) * 4194304)) 16777216 : ℕ) := by
      refine le_ceil (by norm_num) ?_
      push_cast [Nat.cast_sub hb'.le]
      have hb2 : ((j : ℝ) + 1) * 4194304 < 16777216 + zb := by exact_mod_cast hb'
      have a := mul_le_mul_of_nonneg_right h.tb (show (0 : ℝ) ≤ 16777216 + zb - (j + 1) * 4194304 by linarith)
      have b := mul_le_mul_of_nonneg_left (show 16777216 + z - (j + 1 : ℝ) * 4194304 ≤ 16777216 + zb - (j + 1) * 4194304 by linarith) hs
      nlinarith
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  · rw [cond_ble_pos hb']
    refine ⟨?_, by omega⟩
    have key : ((T.ta * ((j + 1) * 4194304 - (16777216 + zb)) / 16777216 : ℕ) : ℝ) ≤ s / c * ((j + 1 : ℝ) * 4194304 - 16777216 - z) := by
      refine div_floor (by norm_num) ?_
      push_cast [Nat.cast_sub hb']
      have hb2 : (16777216 : ℝ) + zb ≤ ((j : ℝ) + 1) * 4194304 := by exact_mod_cast hb'
      have a := mul_le_mul_of_nonneg_right h.ta (show (0 : ℝ) ≤ (j + 1) * 4194304 - (16777216 + zb) by linarith)
      have b := mul_le_mul_of_nonneg_left (show (j + 1 : ℝ) * 4194304 - (16777216 + zb) ≤ (j + 1) * 4194304 - 16777216 - z by linarith) hs
      nlinarith
    push_cast at key ⊢; linarith

theorem le_db3 (h : TlOK T s c τ) (hs : 0 ≤ s / c) (h1 : (za : ℝ) ≤ z) (hj' : j ≤ 5) :
    67108864 + s / c * ((j + 1 : ℝ) * 4194304 - 16777216 - z) ≤ db3 T za j ∧ db3 T za j ≤ 67108864 + 2105400 := by
  have ht := h.tb'
  unfold db3
  rcases lt_or_ge ((j + 1) * 4194304) (16777216 + za) with hb' | hb'
  · rw [cond_ble_neg hb']
    refine ⟨?_, by omega⟩
    have key : ((T.ta * (16777216 + za - (j + 1) * 4194304) / 16777216 : ℕ) : ℝ) ≤ s / c * (16777216 + z - (j + 1 : ℝ) * 4194304) := by
      refine div_floor (by norm_num) ?_
      push_cast [Nat.cast_sub hb'.le]
      have hb2 : ((j : ℝ) + 1) * 4194304 < 16777216 + za := by exact_mod_cast hb'
      have a := mul_le_mul_of_nonneg_right h.ta (show (0 : ℝ) ≤ 16777216 + za - (j + 1) * 4194304 by linarith)
      have b := mul_le_mul_of_nonneg_left (show 16777216 + za - (j + 1 : ℝ) * 4194304 ≤ 16777216 + z - (j + 1) * 4194304 by linarith) hs
      nlinarith
    have k2 : (67108864 : ℝ) - ((T.ta * (16777216 + za - (j + 1) * 4194304) / 16777216 : ℕ) : ℝ) ≤
        ((67108864 - T.ta * (16777216 + za - (j + 1) * 4194304) / 16777216 : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
    linarith
  · rw [cond_ble_pos hb']
    have cl : Lines.ceil (T.tb * ((j + 1) * 4194304 - (16777216 + za))) 16777216 ≤ T.tb :=
      ceil_le_of (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    refine ⟨?_, by omega⟩
    have key : s / c * ((j + 1 : ℝ) * 4194304 - 16777216 - z) ≤ (Lines.ceil (T.tb * ((j + 1) * 4194304 - (16777216 + za))) 16777216 : ℕ) := by
      refine le_ceil (by norm_num) ?_
      push_cast [Nat.cast_sub hb']
      have hb2 : (16777216 : ℝ) + za ≤ ((j : ℝ) + 1) * 4194304 := by exact_mod_cast hb'
      have a := mul_le_mul_of_nonneg_right h.tb (show (0 : ℝ) ≤ (j + 1) * 4194304 - (16777216 + za) by linarith)
      have b := mul_le_mul_of_nonneg_left (show (j + 1 : ℝ) * 4194304 - 16777216 - z ≤ (j + 1) * 4194304 - (16777216 + za) by linarith) hs
      nlinarith
    push_cast at key ⊢; linarith

theorem lo3_range (h : TlOK T s c τ) (hs : 0 ≤ s / c) (h1 : (za : ℝ) ≤ z) (h2 : z ≤ zb) (hzb : zb ≤ 4194304) (hj : 1 ≤ j) (hj' : j ≤ 5)
    (vert near : Bool) (ua ub : ℕ) :
    67108864 - 10565400 ≤ lo3 T vert near za zb ua ub j ∧ hi3 T vert near za zb ua ub j ≤ 67108864 + 10565400 := by
  have a := (da3_le h hs h2 hzb hj hj').2
  have b := (le_db3 h hs h1 hj').2
  have i := h.ic'
  constructor
  · have : 67108864 - 10565400 ≤ lo3a T vert za zb j := by
      unfold lo3a; cases vert <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    unfold lo3
    exact le_cond_max _ _ this _ _
  · have : hi3a T vert za zb j ≤ 67108864 + 10565400 := by
      unfold hi3a; cases vert <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    unfold hi3
    exact cond_min_le _ _ this _ _

/-- Vertical lines: `|d c + w s| < 1/2`, `|-d s + w c| < 1/2` in units `2^-24`, `d = (j+1) Q - 2^24 - z`. -/
theorem mem3_vert (h : TlOK T s c τ) (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : 1 - c = τ / 2 ^ 20 * s) (h1 : (za : ℝ) ≤ z) (h2 : z ≤ zb)
    (hzb : zb ≤ 4194304) (hj : 1 ≤ j) (hj' : j ≤ 5) {near : Bool} {ua ub : ℕ} {u : ℝ} (hu : near = true → z = u * s ∧ (ua : ℝ) ≤ u ∧ u ≤ ub)
    {w : ℝ} (k1 : |c * ((j + 1 : ℝ) * 4194304 - 16777216 - z) + s * w| < 8388608)
    (k2 : |-s * ((j + 1 : ℝ) * 4194304 - 16777216 - z) + c * w| < 8388608) :
    (lo3 T true near za zb ua ub j : ℝ) < w + 67108864 ∧ w + 67108864 < hi3 T true near za zb ua ub j := by
  have hs : 0 ≤ s / c := div_nonneg hs0 hc.le
  obtain ⟨a1, a2⟩ := da3_le h hs h2 hzb hj hj'
  obtain ⟨b1, b2⟩ := le_db3 h hs h1 hj'
  have i := h.ic'
  have i1 := h.ic
  set d : ℝ := (j + 1 : ℝ) * 4194304 - 16777216 - z with hd
  rw [abs_lt] at k1 k2
  have e : 1 / (2 * c) * 16777216 = 8388608 / c := by field_simp; norm_num
  have L1 : s / c * d - 8388608 / c < w := by
    rw [div_mul_eq_mul_div, ← sub_div, div_lt_iff₀ hc]; linarith
  have L2 : w < s / c * d + 8388608 / c := by
    rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hc]; linarith
  have A1 : (lo3a T true za zb j : ℝ) < w + 67108864 := by
    simp only [lo3a, Bool.cond_true]
    rw [Nat.cast_sub (by omega)]; linarith
  have A2 : w + 67108864 < hi3a T true za zb j := by
    simp only [hi3a, Bool.cond_true]
    push_cast; linarith
  unfold lo3 hi3
  simp only [Bool.cond_true]
  cases near
  · exact ⟨by simpa using A1, by simpa using A2⟩
  · obtain ⟨hz, u1, u2⟩ := hu rfl
    have u0 : 0 ≤ u := (Nat.cast_nonneg _).trans u1
    have hb1 := h.hb
    have hb2 := h.hb'
    have s0 : (j = 1 ∨ j = 5) → 0 < s := by
      intro hh
      refine lt_of_le_of_ne hs0 fun h0 => ?_
      have c1 : c = 1 := by rw [← h0] at hsc; linarith
      rw [hz, ← h0] at hd
      rw [← h0, c1, hd] at k1
      rcases hh with rfl | rfl <;> norm_num at k1
    simp only [Bool.true_and]
    constructor
    · by_cases hj1 : j = 1
      · subst hj1
        have hs' := s0 (.inl rfl)
        simp only [show Nat.beq 1 1 = true from rfl, Bool.cond_true]
        rw [Nat.cast_max]
        refine max_lt A1 ?_
        rw [Nat.cast_sub (by omega)]
        have k : ((T.ca * ua / 16777216 : ℕ) : ℝ) ≤ c * u := by
          refine div_floor (by norm_num) ?_
          push_cast
          have := mul_le_mul h.ca u1 (Nat.cast_nonneg _) (by positivity)
          linarith
        have k' : c * u - 8 * τ < w := by
          refine lt_of_mul_lt_mul_left ?_ hs'.le
          have : d = -8388608 - u * s := by rw [hd, hz]; norm_num
          rw [this] at k1
          have := k1.1
          have e2 : s * (8 * τ) = 8388608 * (1 - c) := by rw [hsc]; ring
          nlinarith
        push_cast; linarith
      · rw [show Nat.beq j 1 = false from Bool.eq_false_iff.2 fun hh => hj1 (Nat.eq_of_beq_eq_true hh)]
        exact A1
    · by_cases hj1 : j = 5
      · subst hj1
        have hs' := s0 (.inr rfl)
        simp only [show Nat.beq 5 5 = true from rfl, Bool.cond_true]
        rw [Nat.cast_min]
        refine lt_min A2 ?_
        have k : c * u ≤ (Lines.ceil (T.cb * ub) 16777216 : ℕ) := by
          refine le_ceil (by norm_num) ?_
          push_cast
          have := mul_le_mul h.cb u2 u0 (Nat.cast_nonneg _)
          linarith
        have k' : w < c * u + 8 * τ := by
          refine lt_of_mul_lt_mul_left ?_ hs'.le
          have : d = 8388608 - u * s := by rw [hd, hz]; norm_num
          rw [this] at k1
          have := k1.2
          have e2 : s * (8 * τ) = 8388608 * (1 - c) := by rw [hsc]; ring
          nlinarith
        push_cast; linarith
      · rw [show Nat.beq j 5 = false from Bool.eq_false_iff.2 fun hh => hj1 (Nat.eq_of_beq_eq_true hh)]
        exact A2

/-- Horizontal lines: `|w c + d s| < 1/2`, `|-w s + d c| < 1/2`. -/
theorem mem3_horiz (h : TlOK T s c τ) (hc : 0 < c) (hs0 : 0 ≤ s) (hsc : 1 - c = τ / 2 ^ 20 * s) (h1 : (za : ℝ) ≤ z) (h2 : z ≤ zb)
    (hzb : zb ≤ 4194304) (hj : 1 ≤ j) (hj' : j ≤ 5) {near : Bool} {ua ub : ℕ} (hub : near = true → ub ≤ 9437184) {u : ℝ}
    (hu : near = true → z = u * s ∧ (ua : ℝ) ≤ u ∧ u ≤ ub)
    {w : ℝ} (k1 : |c * w + s * ((j + 1 : ℝ) * 4194304 - 16777216 - z)| < 8388608)
    (k2 : |-s * w + c * ((j + 1 : ℝ) * 4194304 - 16777216 - z)| < 8388608) :
    (lo3 T false near za zb ua ub j : ℝ) < w + 67108864 ∧ w + 67108864 < hi3 T false near za zb ua ub j := by
  have hs : 0 ≤ s / c := div_nonneg hs0 hc.le
  obtain ⟨a1, a2⟩ := da3_le h hs h2 hzb hj hj'
  obtain ⟨b1, b2⟩ := le_db3 h hs h1 hj'
  have i := h.ic'
  have i1 := h.ic
  set d : ℝ := (j + 1 : ℝ) * 4194304 - 16777216 - z with hd
  have da_up : da3 T zb j ≤ 134217728 := by
    have t1 := h.ta
    have : (da3 T zb j : ℝ) ≤ db3 T za j := a1.trans b1
    have : da3 T zb j ≤ db3 T za j := by exact_mod_cast this
    omega
  rw [abs_lt] at k1 k2
  have e : 1 / (2 * c) * 16777216 = 8388608 / c := by field_simp; norm_num
  have L1 : -(s / c * d) - 8388608 / c < w := by
    rw [div_mul_eq_mul_div, ← neg_div, ← sub_div, div_lt_iff₀ hc]; linarith
  have L2 : w < -(s / c * d) + 8388608 / c := by
    rw [div_mul_eq_mul_div, ← neg_div, ← add_div, lt_div_iff₀ hc]; linarith
  have A1 : (lo3a T false za zb j : ℝ) < w + 67108864 := by
    simp only [lo3a, Bool.cond_false]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
  have A2 : w + 67108864 < hi3a T false za zb j := by
    simp only [hi3a, Bool.cond_false]
    push_cast [Nat.cast_sub da_up]; linarith
  unfold lo3 hi3
  simp only [Bool.cond_false]
  cases near
  · exact ⟨by simpa using A1, by simpa using A2⟩
  · obtain ⟨hz, u1, u2⟩ := hu rfl
    have hub := hub rfl
    have u0 : 0 ≤ u := (Nat.cast_nonneg _).trans u1
    have hb1 := h.hb
    have hb2 := h.hb'
    have s0 : (j = 1 ∨ j = 5) → 0 < s := by
      intro hh
      refine lt_of_le_of_ne hs0 fun h0 => ?_
      have c1 : c = 1 := by rw [← h0] at hsc; linarith
      rw [hz, ← h0] at hd
      rw [← h0, c1, hd] at k2
      rcases hh with rfl | rfl <;> norm_num at k2
    simp only [Bool.true_and]
    constructor
    · by_cases hj1 : j = 5
      · subst hj1
        have hs' := s0 (.inr rfl)
        simp only [show Nat.beq 5 5 = true from rfl, Bool.cond_true]
        rw [Nat.cast_max]
        refine max_lt A1 ?_
        have k : c * u ≤ (Lines.ceil (T.cb * ub) 16777216 : ℕ) := by
          refine le_ceil (by norm_num) ?_
          push_cast
          have := mul_le_mul h.cb u2 u0 (Nat.cast_nonneg _)
          linarith
        have cl : Lines.ceil (T.cb * ub) 16777216 ≤ ub := ceil_le_of (by norm_num) (by rw [mul_comm]; exact Nat.mul_le_mul_left _ h.cb')
        have k' : -(c * u) - 8 * τ < w := by
          refine lt_of_mul_lt_mul_left ?_ hs'.le
          have : d = 8388608 - u * s := by rw [hd, hz]; norm_num
          rw [this] at k2
          have := k2.2
          have e2 : s * (8 * τ) = 8388608 * (1 - c) := by rw [hsc]; ring
          nlinarith
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; linarith
      · rw [show Nat.beq j 5 = false from Bool.eq_false_iff.2 fun hh => hj1 (Nat.eq_of_beq_eq_true hh)]
        exact A1
    · by_cases hj1 : j = 1
      · subst hj1
        have hs' := s0 (.inl rfl)
        simp only [show Nat.beq 1 1 = true from rfl, Bool.cond_true]
        rw [Nat.cast_min]
        refine lt_min A2 ?_
        have k : ((T.ca * ua / 16777216 : ℕ) : ℝ) ≤ c * u := by
          refine div_floor (by norm_num) ?_
          push_cast
          have := mul_le_mul h.ca u1 (Nat.cast_nonneg _) (by positivity)
          linarith
        have k' : w < -(c * u) + 8 * τ := by
          refine lt_of_mul_lt_mul_left ?_ hs'.le
          have : d = -8388608 - u * s := by rw [hd, hz]; norm_num
          rw [this] at k2
          have := k2.1
          have e2 : s * (8 * τ) = 8388608 * (1 - c) := by rw [hsc]; ring
          nlinarith
        have k3 : ((67108864 + T.hb : ℕ) : ℝ) - ((T.ca * ua / 16777216 : ℕ) : ℝ) ≤ ((67108864 + T.hb - T.ca * ua / 16777216 : ℕ) : ℝ) := by
          rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
        refine lt_of_lt_of_le ?_ k3
        push_cast at k ⊢; linarith
      · rw [show Nat.beq j 1 = false from Bool.eq_false_iff.2 fun hh => hj1 (Nat.eq_of_beq_eq_true hh)]
        exact A2

end

theorem coord_ok {T : Lines.Tl} {s c τ : ℝ} (h : TlOK T s c τ) (hs : 0 ≤ s) {near : Bool} {a b : ℕ} (hb : b ≤ cond near 9437184 4194304)
    {X : ℝ} (hX : X ∈ Icc (a : ℝ) b) (hm : near = true ∨ (2 ^ 23 * s ≤ X ∧ X ≤ 2 ^ 22 - 2 ^ 23 * s)) {k : ℕ → ℕ → Bool}
    (hk : Lines.coord T near a b k = true) :
    ∃ x y : ℕ, k x y = true ∧ (x : ℝ) ≤ (if near then X * s else X) ∧ (if near then X * s else X) ≤ y ∧ y ≤ 4194304 := by
  have X0 : 0 ≤ X := (Nat.cast_nonneg _).trans hX.1
  cases near
  · simp only [Lines.coord, force_eq] at hk
    simp only [Bool.false_eq_true, false_or] at hm
    have k1 : ((T.sa / 2 : ℕ) : ℝ) ≤ 8388608 * s := div_floor (by norm_num) (by push_cast; linarith [h.sa])
    have ha := h.sa
    have hab := h.sb'
    have hsle : (T.sa : ℝ) ≤ T.sb := h.sa.trans h.sb
    have hsle : T.sa ≤ T.sb := by exact_mod_cast hsle
    have x1 : ((max a (T.sa / 2) : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_max]; exact max_le hX.1 (by linarith [hm.1])
    have x2 : X ≤ ((min b (4194304 - T.sa / 2) : ℕ) : ℝ) := by
      rw [Nat.cast_min]; refine le_min hX.2 ?_
      rw [Nat.cast_sub (by omega)]; push_cast at k1 ⊢; linarith [hm.2]
    have : max a (T.sa / 2) ≤ min b (4194304 - T.sa / 2) := by exact_mod_cast x1.trans x2
    rw [Nat.ble_eq_true_of_le this] at hk
    exact ⟨_, _, hk, by simpa using x1, by simpa using x2, (min_le_right _ _).trans (Nat.sub_le _ _)⟩
  · simp only [Lines.coord, force_eq] at hk
    refine ⟨_, _, hk, ?_, ?_, ?_⟩
    · simp only [ite_true]
      refine div_floor (by norm_num) ?_
      push_cast
      have := mul_le_mul h.sa hX.1 (Nat.cast_nonneg _) (by positivity)
      linarith
    · simp only [ite_true]
      refine le_ceil (by norm_num) ?_
      push_cast
      have := mul_le_mul h.sb hX.2 X0 (Nat.cast_nonneg _)
      linarith
    · refine ceil_le_of (by norm_num) ?_
      have hb : b ≤ 9437184 := hb
      exact (Nat.mul_le_mul h.sb' hb).trans (by norm_num)

/-- Distance of a met line from the centre. -/
theorem dist_lt {c s d w r : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (h1 : c ^ 2 + s ^ 2 = 1) (k1 : |c * d + s * w| < r) (k2 : |-s * d + c * w| < r) :
    |d| < (c + s) * r := by
  rw [abs_lt] at k1 k2 ⊢
  have e : d = c * (c * d + s * w) - s * (-s * d + c * w) := by linear_combination -d * h1
  constructor
  · rw [e]; nlinarith [mul_lt_mul_of_pos_left k1.1 hc, mul_le_mul_of_nonneg_left k2.2.le hs]
  · rw [e]; nlinarith [mul_lt_mul_of_pos_left k1.2 hc, mul_le_mul_of_nonneg_left k2.1.le hs]

theorem line_index {near : Bool} {s c X x0 : ℝ} (c1 : c ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 8) (hX0 : 0 ≤ X) (hX : X ≤ cond near 9437184 4194304)
    (hx : x0 = if near then X * s else X) (hm : near = true ∨ (2 ^ 23 * s ≤ X ∧ X ≤ 2 ^ 22 - 2 ^ 23 * s)) {a : ℕ} {f : ℤ}
    (hd : |(a : ℝ) * 4194304 - f * 4194304 - x0| < (c + s) * 8388608) :
    ∃ j : ℕ, j < 8 ∧ 1 ≤ j ∧ j ≤ 5 ∧ (a : ℤ) = f + j - 3 ∧ use3 near j = true := by
  rw [abs_lt] at hd
  have b1 : (a : ℤ) - f < 3 := by
    have : (((a : ℤ) - f : ℤ) : ℝ) < 3 := by
      push_cast
      cases near
      · simp only [Bool.false_eq_true, false_or, ite_false] at hm hx
        rw [hx] at hd; linarith [hm.2, hd.2]
      · simp only [ite_true, Bool.cond_true] at hx hX
        rw [hx] at hd; nlinarith [hd.2]
    exact_mod_cast this
  cases near
  · simp only [Bool.false_eq_true, false_or, ite_false] at hm hx
    have b2 : -2 < (a : ℤ) - f := by
      have : (-2 : ℝ) < (((a : ℤ) - f : ℤ) : ℝ) := by push_cast; rw [hx] at hd; linarith [hm.1, hd.1]
      exact_mod_cast this
    refine ⟨((a : ℤ) - f + 3).toNat, by omega, by omega, by omega, by omega, ?_⟩
    rw [use3, Bool.cond_false, Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)]; rfl
  · simp only [ite_true, Bool.cond_true] at hx hX
    have b2 : -3 < (a : ℤ) - f := by
      have : (-3 : ℝ) < (((a : ℤ) - f : ℤ) : ℝ) := by push_cast; rw [hx] at hd; nlinarith [hd.1]
      exact_mod_cast this
    refine ⟨((a : ℤ) - f + 3).toNat, by omega, by omega, by omega, by omega, ?_⟩
    rw [use3, Bool.cond_true, Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)]; rfl

theorem use3_range {near : Bool} {j : ℕ} (h : use3 near j = true) : 1 ≤ j ∧ j ≤ 5 := by
  unfold use3 at h
  rw [Bool.and_eq_true] at h
  have b := Nat.le_of_ble_eq_true h.2
  cases near
  · have a := Nat.le_of_ble_eq_true h.1; omega
  · have a := Nat.le_of_ble_eq_true h.1; omega

theorem sk3_false {T : Lines.Tl} {vert near : Bool} {za zb ua ub j : ℕ} :
    sk3 T vert near za zb ua ub j = false ↔ use3 near j = true ∧ lo3 T vert near za zb ua ub j < hi3 T vert near za zb ua ub j := by
  unfold sk3
  generalize hi3 T vert near za zb ua ub j = p
  generalize lo3 T vert near za zb ua ub j = q
  rw [Bool.or_eq_false_iff, Bool.not_eq_false']
  refine and_congr_right fun _ => ?_
  rw [Bool.eq_false_iff, ← not_le]
  exact not_congr ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

theorem rng_aux {v v' l u : ℕ} (h1 : v ≤ v') (h2 : v' ≤ 4194304) (h3 : 67108864 - 10565400 ≤ l) (h4 : l < u) (h5 : u ≤ 67108864 + 10565400) :
    12 * 4194304 ≤ v + l ∧ v + l ≤ v' + u ∧ v' + u < 21 * 4194304 := by omega

set_option maxHeartbeats 2000000 in
/-- **Leaf, tilts ≤ 1/16** (Lemmas 3, 4, 5). -/
theorem box3OK_sound {T : Lines.Tab} {V : ℕ → ℕ → ℕ} {n β N lim W e : ℕ} (hV : TableOK V n) (hT : PackOK T V n β N lim)
    (hW : 0 < W) (hlim : lim * 1000000 ≤ W * (1000000 + e) * 16777216) (kx ky : Bool)
    {xa xb ya yb ta tb : ℕ} (hx : xb ≤ cond kx 9437184 4194304) (hy : yb ≤ cond ky 9437184 4194304) (ht : tb ≤ 65536)
    (h : Lines.box3OK T kx ky xa xb ya yb ta tb = true) :
    ∀ X Y τ : ℝ, X ∈ Icc (xa : ℝ) xb → Y ∈ Icc (ya : ℝ) yb → τ ∈ Icc (ta : ℝ) tb → Mid kx X τ → Mid ky Y τ →
      Good (lineMeasure V n W) (e / 1000000) n (scaled kx X τ) (scaled ky Y τ) τ := by
  intro X Y τ hX hY hτ mX mY g h' g1 g2 h1 h2
  have B := tl_ok hτ.1 hτ.2 ht
  have ta0 : 0 ≤ τ := (Nat.cast_nonneg _).trans hτ.1
  have t1 : τ ≤ 65536 := hτ.2.trans (by exact_mod_cast ht)
  unfold Lines.box3OK at h
  simp only [force_eq] at h
  revert B h
  generalize (⟨_, _, _, _, _, _, _, _⟩ : Lines.Tl) = Tr
  intro B h
  obtain ⟨s, hs⟩ : ∃ s, s = sin (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = cos (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  rw [← hs, ← hc] at B ⊢
  have cs1 : c ^ 2 + s ^ 2 = 1 := by rw [hs, hc]; exact cos_sq_add_sin_sq _
  have q : (τ / 2 ^ 20) ^ 2 ≤ 1 / 256 := by
    have a1 : τ / 2 ^ 20 ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
    have a0 : 0 ≤ τ / 2 ^ 20 := by positivity
    nlinarith
  have c0 : 0 < c := by rw [hc, cos_ang]; exact div_pos (by linarith) (by positivity)
  have c1 : c ≤ 1 := by rw [hc]; exact cos_le_one _
  have s0 : 0 ≤ s := by rw [hs, sin_ang]; positivity
  have s1 : s ≤ 1 / 8 := by
    rw [hs, sin_ang, div_le_iff₀ (by positivity)]
    have a1 : τ / 2 ^ 20 ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [sq_nonneg (τ / 2 ^ 20)]
  have hsc : 1 - c = τ / 2 ^ 20 * s := by
    rw [hs, hc, cos_ang, sin_ang]; field_simp; ring
  have mX' : kx = true ∨ (2 ^ 23 * s ≤ X ∧ X ≤ 2 ^ 22 - 2 ^ 23 * s) := by rw [hs]; exact mX
  have mY' : ky = true ∨ (2 ^ 23 * s ≤ Y ∧ Y ≤ 2 ^ 22 - 2 ^ 23 * s) := by rw [hs]; exact mY
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = scaled kx X τ := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = scaled ky Y τ := ⟨_, rfl⟩
  have ex : x0 = if kx then X * s else X := by rw [hx0, hs]; rfl
  have ey : y0 = if ky then Y * s else Y := by rw [hy0, hs]; rfl
  rw [← hx0, ← hy0]
  obtain ⟨za, zb, h, x1, x2, x3⟩ := coord_ok B s0 hx hX mX' h
  obtain ⟨va, vb, h, y1, y2, y3⟩ := coord_ok B s0 hy hY mY' h
  rw [← ex] at x1 x2
  rw [← ey] at y1 y2
  rw [chords3_eq, chords3_eq] at h
  have acc2 : ∀ a b c d G L : ℕ, Nat.beq (Nat.land (L + (0 + c + d) - (0 + a + b)) G) G = Nat.beq (Nat.land (L + (c + d) - (a + b)) G) G := by
    intro a b c d G L; rw [zero_add, zero_add]
  rw [acc2] at h
  have hsd : 0 ≤ s / c := div_nonneg s0 c0.le
  have X0 : 0 ≤ X := (Nat.cast_nonneg _).trans hX.1
  have Y0 : 0 ≤ Y := (Nat.cast_nonneg _).trans hY.1
  have Xb : X ≤ cond kx 9437184 4194304 := by
    have : (xb : ℝ) ≤ ((cond kx 9437184 4194304 : ℕ) : ℝ) := Nat.cast_le.2 hx
    refine hX.2.trans (this.trans (le_of_eq ?_)); cases kx <;> norm_num
  have Yb : Y ≤ cond ky 9437184 4194304 := by
    have : (yb : ℝ) ≤ ((cond ky 9437184 4194304 : ℕ) : ℝ) := Nat.cast_le.2 hy
    refine hY.2.trans (this.trans (le_of_eq ?_)); cases ky <;> norm_num
  have zab : za ≤ zb := by exact_mod_cast x1.trans x2
  have vab : va ≤ vb := by exact_mod_cast y1.trans y2
  -- points in the frame
  have l1 : ∀ p ∈ openSq 1 ((g : ℝ) / 4 + x0 / 2 ^ 24, (h' : ℝ) / 4 + y0 / 2 ^ 24) c s,
      |c * (p.1 * 16777216 - g * 4194304 - x0) + s * (p.2 * 16777216 - h' * 4194304 - y0)| < 8388608 ∧
      |-s * (p.1 * 16777216 - g * 4194304 - x0) + c * (p.2 * 16777216 - h' * 4194304 - y0)| < 8388608 := by
    intro p hp
    obtain ⟨a, b⟩ := hp
    unfold uc at a; unfold vc at b
    rw [abs_lt] at a b ⊢
    rw [abs_lt]
    simp only at a b
    refine ⟨⟨by linarith [a.1], by linarith [a.2]⟩, by linarith [b.1], by linarith [b.2]⟩
  refine leaf_core hV hT hW hlim (kV := fun j => sk3 Tr true kx za zb xa xb j) (kH := fun j => sk3 Tr false ky va vb ya yb j)
    (pV := fun j => vb + hi3 Tr true kx za zb xa xb j) (qV := fun j => va + lo3 Tr true kx za zb xa xb j)
    (pH := fun j => zb + hi3 Tr false ky va vb ya yb j) (qH := fun j => za + lo3 Tr false ky va vb ya yb j)
    ?_ ?_ h (measurable_openSq _ _ _) g1 g2 h1 h2 ?_ ?_
  · intro j _ hj
    obtain ⟨a, b⟩ := sk3_false.1 hj
    obtain ⟨a1, a2⟩ := use3_range a
    obtain ⟨r1, r2⟩ := lo3_range B hsd x1 x2 x3 a1 a2 true kx xa xb
    exact rng_aux vab y3 r1 b r2
  · intro j _ hj
    obtain ⟨a, b⟩ := sk3_false.1 hj
    obtain ⟨a1, a2⟩ := use3_range a
    obtain ⟨r1, r2⟩ := lo3_range B hsd y1 y2 y3 a1 a2 false ky ya yb
    exact rng_aux zab x3 r1 b r2
  · intro a w hw
    obtain ⟨k1, k2⟩ := l1 _ hw
    simp only at k1 k2
    rw [show (a : ℝ) / 4 * 16777216 = a * 4194304 by ring] at k1 k2
    obtain ⟨j, hj, j1, j5, ha, hu⟩ := line_index c1 s0 s1 X0 Xb ex mX' (dist_lt c0 s0 cs1 k1 k2)
    have ha' : (a : ℝ) = g + j - 3 := by exact_mod_cast ha
    have hdj : (a : ℝ) * 4194304 - g * 4194304 - x0 = (j + 1 : ℝ) * 4194304 - 16777216 - x0 := by rw [ha']; ring
    rw [hdj] at k1 k2
    obtain ⟨m1, m2⟩ := mem3_vert B c0 s0 hsc x1 x2 x3 j1 j5 (near := kx) (ua := xa) (ub := xb) (u := X)
      (fun hh => ⟨by rw [ex, hh]; rfl, hX.1, hX.2⟩) k1 k2
    refine ⟨j, hj, ha, sk3_false.2 ⟨hu, by exact_mod_cast m1.trans m2⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  · intro a w hw
    obtain ⟨k1, k2⟩ := l1 _ hw
    simp only at k1 k2
    rw [show (a : ℝ) / 4 * 16777216 = a * 4194304 by ring] at k1 k2
    have hd := dist_lt (d := a * 4194304 - h' * 4194304 - y0) (w := -(w * 16777216 - g * 4194304 - x0)) c0 s0 cs1
      (by convert k2 using 2; ring) (by rw [← abs_neg]; convert k1 using 2; ring)
    obtain ⟨j, hj, j1, j5, ha, hu⟩ := line_index c1 s0 s1 Y0 Yb ey mY' hd
    have ha' : (a : ℝ) = h' + j - 3 := by exact_mod_cast ha
    have hdj : (a : ℝ) * 4194304 - h' * 4194304 - y0 = (j + 1 : ℝ) * 4194304 - 16777216 - y0 := by rw [ha']; ring
    rw [hdj] at k1 k2
    obtain ⟨m1, m2⟩ := mem3_horiz B c0 s0 hsc y1 y2 y3 j1 j5 (near := ky) (ua := ya) (ub := yb) (u := Y)
      (fun hh => by rw [hh] at hy; exact hy) (fun hh => ⟨by rw [ey, hh]; rfl, hY.1, hY.2⟩) k1 k2
    refine ⟨j, hj, ha, sk3_false.2 ⟨hu, by exact_mod_cast m1.trans m2⟩, ?_, ?_⟩ <;> push_cast <;> linarith

end SquareCover.Sound

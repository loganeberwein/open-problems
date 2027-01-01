import SquareCover.Sound.AffModel

/-! The loops over the lines in the second-order checker. -/

namespace SquareCover.Sound

open Real Aff

/-- `φ = m + h τ ± d`. -/
def IsEnc (E : En) (φ τ : ℝ) : Prop := |φ - E.m - E.h * τ| ≤ E.d

theorem mkE_sound {vert : Bool} {al : Fm} {a t q0 qx qt r : ℤ} {k : Fm → Bool} (h : Aff.mkE vert al a t q0 qx qt r k = true) :
    ∃ f : Fm, k f = true ∧ ∀ ξ η τ : ℝ, f.ev ξ η τ = al.ev ξ η τ + (a + t * τ) + (q0 + qx * cond vert ξ η + qt * τ) + r := by
  unfold Aff.mkE Aff.mkF at h
  cases vert <;> simp only [aforceI_eq, iadd_eq] at h <;> refine ⟨_, h, fun ξ η τ => ?_⟩ <;> unfold Fm.ev <;> push_cast <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring

theorem neg_cast (b : Bool) (z : ℤ) : ((Aff.neg b z : ℤ) : ℝ) = cond b (-1) 1 * z := by
  unfold Aff.neg; cases b
  · simp
  · simp only [Bool.cond_true]; rw [show Int.neg z = -z from rfl]; push_cast; ring

/-- Result of a loop over the lines `s, …, s + n - 1`: the accumulator grows by the mass of intervals that contain the chords. -/
def Out (C W mi mj s n : ℕ) (A A' : Acc) (ξ η τ : ℝ) (P : ℕ → ℝ → Prop) : Prop :=
  ∀ m (F : ℕ → ℝ → ℝ), (∀ i < n, Link C W mi mj (s + i) m (F (s + i))) → ∃ l u : ℕ → ℝ,
    (∀ i < n, l (s + i) ≤ u (s + i) ∧ ∀ y, P (s + i) y → l (s + i) ≤ y ∧ y ≤ u (s + i)) ∧
    A'.val m ξ η τ = A.val m ξ η τ + ∑ i ∈ Finset.range n, (F (s + i) (u (s + i)) - F (s + i) (l (s + i)))

theorem Out.zero {C W mi mj s : ℕ} {A : Acc} {ξ η τ : ℝ} {P : ℕ → ℝ → Prop} : Out C W mi mj s 0 A A ξ η τ P :=
  fun _ _ _ => ⟨fun _ => 0, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), by simp⟩

theorem Out.step {C W mi mj s n : ℕ} {A A1 A2 : Acc} {ξ η τ : ℝ} {P : ℕ → ℝ → Prop}
    (h1 : ∀ m F, Link C W mi mj (s + n) m F → ∃ l u : ℝ, l ≤ u ∧ (∀ y, P (s + n) y → l ≤ y ∧ y ≤ u) ∧
      A1.val m ξ η τ = A.val m ξ η τ + (F u - F l)) (h2 : Out C W mi mj s n A1 A2 ξ η τ P) : Out C W mi mj s (n + 1) A A2 ξ η τ P := by
  intro m F hF
  obtain ⟨l0, u0, a1, a2, a3⟩ := h1 m _ (hF n (Nat.lt_succ_self n))
  obtain ⟨l, u, b1, b2⟩ := h2 m F fun i hi => hF i (Nat.lt_succ_of_lt hi)
  refine ⟨fun i => if i = s + n then l0 else l i, fun i => if i = s + n then u0 else u i, fun i hi => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with g | g
    · simp only [show s + i ≠ s + n by omega, ite_false]; exact b1 i g
    · subst g; simp only [ite_true]; exact ⟨a1, a2⟩
  · rw [b2, a3, Finset.sum_range_succ]
    simp only [ite_true]
    rw [Finset.sum_congr rfl fun i hi => ?_, add_assoc, add_comm (F (s + n) u0 - F (s + n) l0)]
    have := Finset.mem_range.1 hi
    simp only [show s + i ≠ s + n by omega, ite_false]

/-- The other coordinate is known up to `ral`. -/
def Near (al : Fm) (ral : ℕ) (ξ η τ Y : ℝ) : Prop := |Y - al.ev ξ η τ| ≤ ral

theorem bd_step {b n t : ℕ} : b + 2 ^ t + n * 2 ^ t = b + (n + 1) * 2 ^ t := by ring

/-- Conditions for a point of line `i` at height `y`, tilts `≥ 1/16`; `e` is the distance of the centre from the line. -/
def CondR (vert : Bool) (IS IC Ct Tn Y e y : ℝ) : Prop :=
  y ≤ Y + IC + cond vert (-1) 1 * (Tn * e / 16777216) ∧ Y - IC + cond vert (-1) 1 * (Tn * e / 16777216) ≤ y ∧
  y ≤ Y + IS - cond vert (-1) 1 * (Ct * e / 16777216) ∧ Y - IS - cond vert (-1) 1 * (Ct * e / 16777216) ≤ y

theorem nots (vert : Bool) : (cond (!vert) (-1) 1 : ℝ) = -cond vert (-1) 1 := by cases vert <;> norm_num
theorem sg_abs (vert : Bool) (x : ℝ) : |cond vert (-1) 1 * x| = |x| := by cases vert <;> simp

theorem linesR_sound {C W mi mj : ℕ} (hT : Tabs C W) {vert : Bool} {A1 A2 B1 B2 : En} {al : Fm} {ral : ℕ} {c : ℤ} {w : ℕ} {k : Acc → Bool} :
    ∀ (n : ℕ) (A : Acc) (b d : ℕ), Aff.linesR C W mi mj vert A1 A2 B1 B2 al ral c w n A k = true → A.Bd b d →
      b + n * 2 ^ 41 + 2 ^ 42 < 2 ^ 48 → d + n * 2 ^ 37 + 2 ^ 37 < 2 ^ 48 →
      ∃ A', k A' = true ∧ A'.Bd (b + n * 2 ^ 41) (d + n * 2 ^ 37) ∧ ∀ ξ η τ, Cube ξ η τ → ∀ IS IC Ct Tn Y : ℝ,
        IsEnc A1 IS τ → IsEnc A2 IC τ → IsEnc B1 Ct τ → IsEnc B2 Tn τ → Near al ral ξ η τ Y →
        Out C W mi mj 0 n A A' ξ η τ fun i y => CondR vert IS IC Ct Tn Y (c + 12582912 - 4194304 * i + w * cond vert ξ η) y
  | 0, A, b, d, h, hA, _, _ => ⟨A, h, by simpa using hA, fun ξ η τ _ IS IC Ct Tn Y _ _ _ _ _ => Out.zero⟩
  | n + 1, A, b, d, h, hA, hb, hd => by
    rw [Aff.linesR] at h
    simp only [aforceI_eq, aforce_eq] at h
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = Int.sub (Int.add c 12582912) (.ofNat (4194304 * n)) := ⟨_, rfl⟩
    rw [← he] at h
    have her : (e : ℝ) = c + 12582912 - 4194304 * n := by rw [he, isub_eq, iadd_eq, Int.ofNat_eq_natCast]; push_cast; ring
    -- open all forms; the enclosures of the products hold for each true value
    obtain ⟨q0, qx, qt, r, h, K2⟩ := prod_sound h
    obtain ⟨h1, h, H1⟩ := mkE_sound h
    obtain ⟨l1, h, L1⟩ := mkE_sound h
    obtain ⟨p0, px, pt, r', h, K1⟩ := prod_sound h
    obtain ⟨h2, h, H2⟩ := mkE_sound h
    obtain ⟨l2, h, L2⟩ := mkE_sound h
    have hb' : b + 2 ^ 42 < 2 ^ 48 := lt_of_le_of_lt (by omega) hb
    have hd' : d + 2 ^ 37 < 2 ^ 48 := lt_of_le_of_lt (by omega) hd
    obtain ⟨A', h, B, V⟩ := chord_sound h hT hA hb' hd'
    obtain ⟨A'', h, B', V'⟩ := linesR_sound hT n A' _ _ h B (by rw [bd_step]; exact hb) (by rw [bd_step]; exact hd)
    rw [bd_step, bd_step] at B'
    refine ⟨A'', h, B', fun ξ η τ hq IS IC Ct Tn Y e1 e2 e3 e4 hY => Out.step ?_ (V' ξ η τ hq IS IC Ct Tn Y e1 e2 e3 e4 hY)⟩
    intro m F hF
    rw [zero_add] at hF
    obtain ⟨l, u, a1, a2, a3⟩ := V m F hF ξ η τ hq
    refine ⟨l, u, a1, fun y hy => ?_, a3⟩
    obtain ⟨c1, c2, c3, c4⟩ := hy
    have hz : |cond vert ξ η| ≤ 1 := by cases vert; exacts [hq.2.1, hq.1]
    have K2 := K2 Tn (cond vert ξ η) τ e4 hz hq.2.2
    have K1 := K1 Ct (cond vert ξ η) τ e3 hz hq.2.2
    have H1 := H1 ξ η τ
    have L1 := L1 ξ η τ
    have H2 := H2 ξ η τ
    have L2 := L2 ξ η τ
    rw [neg_cast, neg_cast, neg_cast] at H1 L1
    rw [neg_cast, neg_cast, neg_cast, nots] at H2 L2
    push_cast [Int.ofNat_eq_natCast, show ∀ z : ℤ, Int.neg z = -z from fun _ => rfl] at H1 L1 H2 L2
    have ee : (c : ℝ) + 12582912 - 4194304 * ((0 + n : ℕ) : ℝ) + w * cond vert ξ η = e + w * cond vert ξ η := by rw [her]; push_cast; ring
    simp only [ee] at c1 c2 c3 c4
    unfold IsEnc at e1 e2
    unfold Near at hY
    have s2 := sg_abs vert (Tn * (e + w * cond vert ξ η) / 16777216 - (q0 + qx * cond vert ξ η + qt * τ))
    have s1 := sg_abs vert (Ct * (e + w * cond vert ξ η) / 16777216 - (p0 + px * cond vert ξ η + pt * τ))
    rw [← s2] at K2
    rw [← s1] at K1
    rw [abs_le] at e1 e2 hY K1 K2
    apply a2 y
    · rw [L1]; linarith [e2.1, e2.2, hY.1, hY.2, K2.1, K2.2]
    · rw [L2]; linarith [e1.1, e1.2, hY.1, hY.2, K1.1, K1.2]
    · rw [H1]; linarith [e2.1, e2.2, hY.1, hY.2, K2.1, K2.2]
    · rw [H2]; linarith [e1.1, e1.2, hY.1, hY.2, K1.1, K1.2]

/-- The same for small tilts and an offset not near a grid line. -/
def CondM (vert : Bool) (IC Tn Y e y : ℝ) : Prop :=
  y ≤ Y + IC + cond vert (-1) 1 * (Tn * e / 16777216) ∧ Y - IC + cond vert (-1) 1 * (Tn * e / 16777216) ≤ y

theorem linesM_sound {C W mi mj : ℕ} (hT : Tabs C W) {vert : Bool} {A2 B2 : En} {al : Fm} {ral : ℕ} {c : ℤ} {w : ℕ} {k : Acc → Bool} :
    ∀ (n : ℕ) (A : Acc) (b d : ℕ), Aff.linesM C W mi mj vert A2 B2 al ral c w n A k = true → A.Bd b d →
      b + n * 2 ^ 41 + 2 ^ 42 < 2 ^ 48 → d + n * 2 ^ 37 + 2 ^ 37 < 2 ^ 48 →
      ∃ A', k A' = true ∧ A'.Bd (b + n * 2 ^ 41) (d + n * 2 ^ 37) ∧ ∀ ξ η τ, Cube ξ η τ → ∀ IC Tn Y : ℝ,
        IsEnc A2 IC τ → IsEnc B2 Tn τ → Near al ral ξ η τ Y →
        Out C W mi mj 2 n A A' ξ η τ fun i y => CondM vert IC Tn Y (c + 12582912 - 4194304 * i + w * cond vert ξ η) y
  | 0, A, b, d, h, hA, _, _ => ⟨A, h, by simpa using hA, fun ξ η τ _ IC Tn Y _ _ _ => Out.zero⟩
  | n + 1, A, b, d, h, hA, hb, hd => by
    rw [Aff.linesM] at h
    simp only [aforceI_eq, aforce_eq] at h
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = Int.sub (Int.add c 4194304) (.ofNat (4194304 * n)) := ⟨_, rfl⟩
    rw [← he] at h
    have her : (e : ℝ) = c + 4194304 - 4194304 * n := by rw [he, isub_eq, iadd_eq, Int.ofNat_eq_natCast]; push_cast; ring
    obtain ⟨q0, qx, qt, r, h, K2⟩ := prod_sound h
    obtain ⟨h1, h, H1⟩ := mkE_sound h
    obtain ⟨l1, h, L1⟩ := mkE_sound h
    have hb' : b + 2 ^ 42 < 2 ^ 48 := lt_of_le_of_lt (by omega) hb
    have hd' : d + 2 ^ 37 < 2 ^ 48 := lt_of_le_of_lt (by omega) hd
    obtain ⟨A', h, B, V⟩ := chord_sound h hT hA hb' hd'
    obtain ⟨A'', h, B', V'⟩ := linesM_sound hT n A' _ _ h B (by rw [bd_step]; exact hb) (by rw [bd_step]; exact hd)
    rw [bd_step, bd_step] at B'
    refine ⟨A'', h, B', fun ξ η τ hq IC Tn Y e2 e4 hY => Out.step ?_ (V' ξ η τ hq IC Tn Y e2 e4 hY)⟩
    intro m F hF
    rw [show 2 + n = n + 2 by ring] at hF
    obtain ⟨l, u, a1, a2, a3⟩ := V m F hF ξ η τ hq
    refine ⟨l, u, a1, fun y hy => ?_, a3⟩
    obtain ⟨c1, c2⟩ := hy
    have hz : |cond vert ξ η| ≤ 1 := by cases vert; exacts [hq.2.1, hq.1]
    have K2 := K2 Tn (cond vert ξ η) τ e4 hz hq.2.2
    have H1 := H1 ξ η τ
    have L1 := L1 ξ η τ
    rw [neg_cast, neg_cast, neg_cast] at H1 L1
    push_cast [Int.ofNat_eq_natCast, show ∀ z : ℤ, Int.neg z = -z from fun _ => rfl] at H1 L1
    have ee : (c : ℝ) + 12582912 - 4194304 * ((2 + n : ℕ) : ℝ) + w * cond vert ξ η = e + w * cond vert ξ η := by rw [her]; push_cast; ring
    simp only [ee] at c1 c2
    unfold IsEnc at e2
    unfold Near at hY
    have s2 := sg_abs vert (Tn * (e + w * cond vert ξ η) / 16777216 - (q0 + qx * cond vert ξ η + qt * τ))
    rw [← s2] at K2
    rw [abs_le] at e2 hY K2
    have a : l1.ev ξ η τ ≤ y := by rw [L1]; linarith [e2.1, e2.2, hY.1, hY.2, K2.1, K2.2]
    have b : y ≤ h1.ev ξ η τ := by rw [H1]; linarith [e2.1, e2.2, hY.1, hY.2, K2.1, K2.2]
    exact a2 y a a b b

theorem quart_bounds (z : ℤ) : (Aff.quart z : ℝ) ≤ z / 4 ∧ (z : ℝ) / 4 ≤ Aff.quart z + 1 := by
  have key : 4 * Aff.quart z ≤ z ∧ z ≤ 4 * Aff.quart z + 4 := by
    cases z with
    | ofNat n => simp only [Aff.quart, Int.ofNat_eq_natCast]; omega
    | negSucc n => simp only [Aff.quart, Int.negSucc_eq]; omega
  have h1 : ((4 * Aff.quart z : ℤ) : ℝ) ≤ z := Int.cast_le.2 key.1
  have h2 : (z : ℝ) ≤ ((4 * Aff.quart z + 4 : ℤ) : ℝ) := Int.cast_le.2 key.2
  push_cast at h1 h2; constructor <;> linarith

/-- Small tilts, offset `u sin θ`: `Kv u`, `Cv u` are the products with `s tan θ` and `cos θ`; `th = tan (θ/2) / 2`; `p` is the line. -/
def CondN (vert : Bool) (IC Tn Kv Cv th Y u : ℝ) (i : ℕ) (y : ℝ) : Prop :=
  y ≤ Y + IC + cond vert (-1) 1 * (Kv * u / 16777216) - cond vert (-1) 1 * (Tn * ((i : ℝ) - 3) / 4) ∧
  Y - IC + cond vert (-1) 1 * (Kv * u / 16777216) - cond vert (-1) 1 * (Tn * ((i : ℝ) - 3) / 4) ≤ y ∧
  (i = cond vert 5 1 → y ≤ Y + th - cond vert (-1) 1 * (Cv * u / 16777216)) ∧
  (i = cond vert 1 5 → Y - th - cond vert (-1) 1 * (Cv * u / 16777216) ≤ y)

theorem linesN_sound {C W mi mj : ℕ} (hT : Tabs C W) {vert : Bool} {A2 B2 K Cc : En} {hm hh : ℕ} {al : Fm} {ral : ℕ} {c : ℤ} {w : ℕ} {k : Acc → Bool} :
    ∀ (n : ℕ) (A : Acc) (b d : ℕ), n ≤ 5 → Aff.linesN C W mi mj vert A2 B2 K Cc hm hh al ral c w n A k = true → A.Bd b d →
      b + n * 2 ^ 41 + 2 ^ 42 < 2 ^ 48 → d + n * 2 ^ 37 + 2 ^ 37 < 2 ^ 48 →
      ∃ A', k A' = true ∧ A'.Bd (b + n * 2 ^ 41) (d + n * 2 ^ 37) ∧ ∀ ξ η τ, Cube ξ η τ → ∀ IC Tn Kv Cv Y : ℝ,
        IsEnc A2 IC τ → IsEnc B2 Tn τ → IsEnc K Kv τ → IsEnc Cc Cv τ → Near al ral ξ η τ Y →
        Out C W mi mj 1 n A A' ξ η τ fun i y => CondN vert IC Tn Kv Cv (hm + hh * τ) Y (c + w * cond vert ξ η) i y
  | 0, A, b, d, _, h, hA, _, _ => ⟨A, h, by simpa using hA, fun ξ η τ _ IC Tn Kv Cv Y _ _ _ _ _ => Out.zero⟩
  | n + 1, A, b, d, hn, h, hA, hb, hd => by
    rw [Aff.linesN] at h
    obtain ⟨q0, qx, qt, r, h, K2⟩ := prod_sound h
    simp only [aforceI_eq, aforce_eq] at h
    obtain ⟨p, hp⟩ : ∃ p : ℤ, p = Int.sub (.ofNat n) 2 := ⟨_, rfl⟩
    rw [← hp] at h
    have hpr : (p : ℝ) = n - 2 := by rw [hp, isub_eq, Int.ofNat_eq_natCast]; push_cast; ring
    obtain ⟨h1, h, H1⟩ := mkE_sound h
    obtain ⟨l1, h, L1⟩ := mkE_sound h
    obtain ⟨p0, px, pt, r', h, K1⟩ := prod_sound h
    have hb' : b + 2 ^ 42 < 2 ^ 48 := lt_of_le_of_lt (by omega) hb
    have hd' : d + 2 ^ 37 < 2 ^ 48 := lt_of_le_of_lt (by omega) hd
    -- the two forms used, whichever branch is taken
    have key : ∃ h2 l2 : Fm, Aff.chord C W mi mj (n + 1) h1 h2 l1 l2 A (fun A => Aff.linesN C W mi mj vert A2 B2 K Cc hm hh al ral c w n A k) = true ∧
        ∀ ξ η τ, Cube ξ η τ → ∀ Cv Y : ℝ, IsEnc Cc Cv τ → Near al ral ξ η τ Y → ∀ y,
          (n + 1 = cond vert 5 1 → y ≤ Y + (hm + hh * τ) - cond vert (-1) 1 * (Cv * (c + w * cond vert ξ η) / 16777216)) →
          (n + 1 = cond vert 1 5 → Y - (hm + hh * τ) - cond vert (-1) 1 * (Cv * (c + w * cond vert ξ η) / 16777216) ≤ y) →
          l1.ev ξ η τ ≤ y → y ≤ h1.ev ξ η τ → l2.ev ξ η τ ≤ y ∧ y ≤ h2.ev ξ η τ := by
      have hzz : ∀ {ξ η τ : ℝ}, Cube ξ η τ → |cond vert ξ η| ≤ 1 := fun hq => by cases vert; exacts [hq.2.1, hq.1]
      split at h
      · next hc =>
        obtain ⟨h2, h, H2⟩ := mkE_sound h
        refine ⟨h2, l1, h, fun ξ η τ hq Cv Y e3 hY y g1 g2 g3 g4 => ⟨g3, ?_⟩⟩
        have hi : n + 1 = cond vert 5 1 := by
          cases vert
          · have := Nat.eq_of_beq_eq_true hc; simp only [Bool.cond_false]; omega
          · have := Nat.eq_of_beq_eq_true hc; simp only [Bool.cond_true]; omega
        have g1 := g1 hi
        have K1 := K1 Cv (cond vert ξ η) τ e3 (hzz hq) hq.2.2
        have H2 := H2 ξ η τ
        rw [neg_cast, neg_cast, neg_cast, nots] at H2
        push_cast [Int.ofNat_eq_natCast] at H2
        unfold Near at hY
        have s1 := sg_abs vert (Cv * (c + w * cond vert ξ η) / 16777216 - (p0 + px * cond vert ξ η + pt * τ))
        rw [← s1] at K1
        rw [abs_le] at hY K1
        rw [H2]; linarith [hY.1, hY.2, K1.1, K1.2]
      · split at h
        · next hc =>
          obtain ⟨l2, h, L2⟩ := mkE_sound h
          refine ⟨h1, l2, h, fun ξ η τ hq Cv Y e3 hY y g1 g2 g3 g4 => ⟨?_, g4⟩⟩
          have hi : n + 1 = cond vert 1 5 := by
            cases vert
            · have := Nat.eq_of_beq_eq_true hc; simp only [Bool.cond_false]; omega
            · have := Nat.eq_of_beq_eq_true hc; simp only [Bool.cond_true]; omega
          have g2 := g2 hi
          have K1 := K1 Cv (cond vert ξ η) τ e3 (hzz hq) hq.2.2
          have L2 := L2 ξ η τ
          rw [neg_cast, neg_cast, neg_cast, nots] at L2
          push_cast [Int.ofNat_eq_natCast, show ∀ z : ℤ, Int.neg z = -z from fun _ => rfl] at L2
          unfold Near at hY
          have s1 := sg_abs vert (Cv * (c + w * cond vert ξ η) / 16777216 - (p0 + px * cond vert ξ η + pt * τ))
          rw [← s1] at K1
          rw [abs_le] at hY K1
          rw [L2]; linarith [hY.1, hY.2, K1.1, K1.2]
        · exact ⟨h1, l1, h, fun ξ η τ hq Cv Y e3 hY y g1 g2 g3 g4 => ⟨g3, g4⟩⟩
    obtain ⟨h2, l2, h, KEY⟩ := key
    obtain ⟨A', h, B, V⟩ := chord_sound h hT hA hb' hd'
    obtain ⟨A'', h, B', V'⟩ := linesN_sound hT n A' _ _ (Nat.le_of_succ_le hn) h B (by rw [bd_step]; exact hb) (by rw [bd_step]; exact hd)
    rw [bd_step, bd_step] at B'
    refine ⟨A'', h, B', fun ξ η τ hq IC Tn Kv Cv Y e2 e4 e5 e3 hY => Out.step ?_ (V' ξ η τ hq IC Tn Kv Cv Y e2 e4 e5 e3 hY)⟩
    intro m F hF
    rw [show 1 + n = n + 1 by ring] at hF
    obtain ⟨l, u, a1, a2, a3⟩ := V m F hF ξ η τ hq
    refine ⟨l, u, a1, fun y hy => ?_, a3⟩
    obtain ⟨c1, c2, c3, c4⟩ := hy
    rw [show 1 + n = n + 1 by ring] at c1 c2 c3 c4
    have hz : |cond vert ξ η| ≤ 1 := by cases vert; exacts [hq.2.1, hq.1]
    have K2 := K2 Kv (cond vert ξ η) τ e5 hz hq.2.2
    have H1 := H1 ξ η τ
    have L1 := L1 ξ η τ
    rw [neg_cast, neg_cast, neg_cast] at H1 L1
    push_cast [Int.ofNat_eq_natCast, iadd_eq, isub_eq, neg_cast, nots, show ∀ z : ℤ, Int.neg z = -z from fun _ => rfl] at H1 L1
    -- the term `T p / 4`
    obtain ⟨u1, u2⟩ := quart_bounds (Int.mul (.ofNat B2.m) p)
    obtain ⟨v1, v2⟩ := quart_bounds (Int.mul B2.h p)
    have em : ((Int.mul (.ofNat B2.m) p : ℤ) : ℝ) = B2.m * p := by rw [show Int.mul (.ofNat B2.m) p = (B2.m : ℤ) * p from rfl]; push_cast; ring
    have eh : ((Int.mul B2.h p : ℤ) : ℝ) = B2.h * p := by rw [show Int.mul B2.h p = B2.h * p from rfl]; push_cast; ring
    rw [em] at u1 u2
    rw [eh] at v1 v2
    obtain ⟨Qm, hQm⟩ : ∃ Q : ℤ, Q = Aff.quart (Int.mul (.ofNat B2.m) p) := ⟨_, rfl⟩
    obtain ⟨Qh, hQh⟩ : ∃ Q : ℤ, Q = Aff.quart (Int.mul B2.h p) := ⟨_, rfl⟩
    have em' : Aff.quart (Int.mul (B2.m : ℤ) p) = Qm := hQm.symm
    rw [← hQm] at u1 u2
    rw [← hQh] at v1 v2 H1 L1
    rw [em'] at H1 L1
    have pp : |(p : ℝ)| ≤ 2 := by rw [hpr, abs_le]; have : (n : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_succ_le_succ hn
                                  constructor <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have T4 : |Tn * p / 4 - (Qm + Qh * τ)| ≤ B2.d + 2 := by
      have t1 : Tn * p / 4 - (Qm + Qh * τ) = (Tn - B2.m - B2.h * τ) * p / 4 + (B2.m * p / 4 - Qm) + (B2.h * p / 4 - Qh) * τ := by ring
      have t2 : |(Tn - B2.m - B2.h * τ) * p / 4| ≤ B2.d := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num)]
        have := mul_le_mul e4 pp (abs_nonneg _) (Nat.cast_nonneg _)
        linarith [(Nat.cast_nonneg B2.d : (0 : ℝ) ≤ B2.d)]
      have t3 : |((B2.h : ℝ) * p / 4 - Qh) * τ| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) hq.2.2
      rw [t1]; rw [abs_le] at t2 t3 ⊢; constructor <;> linarith [t2.1, t2.2, t3.1, t3.2]
    have s2 := sg_abs vert (Kv * (c + w * cond vert ξ η) / 16777216 - (q0 + qx * cond vert ξ η + qt * τ))
    have s4 := sg_abs vert (Tn * p / 4 - (Qm + Qh * τ))
    have e33 : Tn * (((n + 1 : ℕ) : ℝ) - 3) / 4 = Tn * p / 4 := by rw [hpr]; push_cast; ring
    rw [e33] at c1 c2
    have hY' := hY
    unfold IsEnc at e2
    unfold Near at hY'
    rw [← s2] at K2
    rw [← s4] at T4
    rw [abs_le] at e2 hY' K2 T4
    have a : l1.ev ξ η τ ≤ y := by rw [L1]; linarith [e2.1, e2.2, hY'.1, hY'.2, K2.1, K2.2, T4.1, T4.2]
    have b : y ≤ h1.ev ξ η τ := by rw [H1]; linarith [e2.1, e2.2, hY'.1, hY'.2, K2.1, K2.2, T4.1, T4.2]
    obtain ⟨g1, g2⟩ := KEY ξ η τ hq Cv Y e3 hY y c3 c4 a b
    exact a2 y a g1 b g2

end SquareCover.Sound

import SquareCover.Sound.Leaf3
import SquareCover.Aff.Check

/-! Linear enclosures used by the second-order checker (`Aff/Check.lean`): `enc`, `prod`, `mkE`. -/

namespace SquareCover.Sound

open Real

theorem aforce_eq {α : Type} (n : ℕ) (f : ℕ → α) : Aff.force n f = f n := by cases n <;> rfl
theorem aforceI_eq {α : Type} (z : ℤ) (f : ℤ → α) : Aff.forceI z f = f z := by
  cases z <;> simp only [Aff.forceI, aforce_eq]

/-- `Aff.fl z = ⌊z / 2^24⌋`. -/
theorem fl_bounds (z : ℤ) : (Aff.fl z : ℝ) ≤ z / 16777216 ∧ (z : ℝ) / 16777216 < Aff.fl z + 1 := by
  have key : Aff.fl z * 16777216 ≤ z ∧ z < (Aff.fl z + 1) * 16777216 := by
    cases z with
    | ofNat n => simp only [Aff.fl, Int.ofNat_eq_natCast]; omega
    | negSucc n => simp only [Aff.fl, Int.negSucc_eq]; omega
  have h1 : ((Aff.fl z * 16777216 : ℤ) : ℝ) ≤ z := Int.cast_le.2 key.1
  have h2 : (z : ℝ) < (((Aff.fl z + 1) * 16777216 : ℤ) : ℝ) := Int.cast_lt.2 key.2
  push_cast at h1 h2
  exact ⟨by rw [le_div_iff₀ (by norm_num)]; exact h1, by rw [div_lt_iff₀ (by norm_num)]; exact h2⟩

def halfZ (E : ℤ) : ℤ := match E with | .ofNat n => .ofNat (n / 2) | .negSucc n => .negSucc (n / 2)
theorem half_floor (E : ℤ) : 2 * halfZ E ≤ E ∧ E ≤ 2 * halfZ E + 1 := by
  cases E with
  | ofNat n => simp only [halfZ, Int.ofNat_eq_natCast]; omega
  | negSucc n => simp only [halfZ, Int.negSucc_eq]; omega

/-- Rounded enclosure of a function that lies between its secant and the parallel through the midpoint. -/
theorem enc_sound {a b m : ℕ} {k : ℕ → ℤ → ℕ → Bool} (h : Aff.enc a b m k = true) {fa fb fm : ℝ}
    (ha : (a : ℝ) ≤ fa ∧ fa < a + 1) (hb : (b : ℝ) ≤ fb ∧ fb < b + 1) (hm : (m : ℝ) ≤ fm ∧ fm < m + 1) :
    ∃ (H : ℤ) (d : ℕ), k m H d = true ∧ ∀ φ τ : ℝ, |τ| ≤ 1 → |φ - (fm + (fb - fa) / 2 * τ)| ≤ |(fa + fb) / 2 - fm| → |φ - m - H * τ| ≤ d := by
  simp only [Aff.enc, aforce_eq, aforceI_eq] at h
  refine ⟨_, _, h, fun φ τ hτ hφ => ?_⟩
  have e0 : Int.subNatNat b a = (b : ℤ) - a := Int.subNatNat_eq_coe
  have e1 : Int.subNatNat (a + b) (2 * m) = ((a + b : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) := Int.subNatNat_eq_coe
  rw [e0, e1]
  set E : ℤ := (b : ℤ) - a with hE
  have k1 := half_floor E
  change |φ - m - ((halfZ E : ℤ) : ℝ) * τ| ≤ _
  generalize halfZ E = H at *
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (((a + b : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)).natAbs / 2 := ⟨_, rfl⟩
  rw [← hq]
  have k2 : (a : ℤ) + b - 2 * m ≤ 2 * q + 1 ∧ -(2 * q + 1 : ℤ) ≤ (a : ℤ) + b - 2 * m := by omega
  have r1 : (2 * H : ℝ) ≤ b - a := by have := k1.1; rw [hE] at this; exact_mod_cast this
  have r2 : (b : ℝ) - a ≤ 2 * H + 1 := by have := k1.2; rw [hE] at this; exact_mod_cast this
  have r3 : (a : ℝ) + b - 2 * m ≤ 2 * q + 1 := by exact_mod_cast k2.1
  have r4 : -(2 * q + 1 : ℝ) ≤ (a : ℝ) + b - 2 * m := by exact_mod_cast k2.2
  have g : |(fa + fb) / 2 - fm| ≤ q + 3 / 2 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hm.1, hm.2]
  have s : |((fb - fa) / 2 - H) * τ| ≤ 1 := by
    rw [abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) hτ
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have t := hφ.trans g
  rw [abs_le] at t s ⊢
  push_cast
  constructor <;> nlinarith [hm.1, hm.2, t.1, t.2, s.1, s.2]

/-- Rounded product `φ (e + w ξ)`; `φ` is in units `2^-24`. -/
theorem prod_sound {m d w : ℕ} {H e : ℤ} {k : ℤ → ℤ → ℤ → ℕ → Bool} (h : Aff.prod m H d e w k = true) :
    ∃ (a x t : ℤ) (r : ℕ), k a x t r = true ∧ ∀ φ ξ τ : ℝ, |φ - m - H * τ| ≤ d → |ξ| ≤ 1 → |τ| ≤ 1 →
      |φ * (e + w * ξ) / 16777216 - (a + x * ξ + t * τ)| ≤ r := by
  simp only [Aff.prod, aforce_eq, aforceI_eq] at h
  refine ⟨_, _, _, _, h, fun φ ξ τ hφ hξ hτ => ?_⟩
  have key := lemmaH2 (e₀ := (e : ℝ)) (w := (w : ℝ)) hφ (Nat.cast_nonneg w) hξ hτ
  obtain ⟨a1, a2⟩ := fl_bounds (Int.mul (.ofNat m) e)
  obtain ⟨t1, t2⟩ := fl_bounds (Int.mul H e)
  have ea : ((Int.mul (.ofNat m) e : ℤ) : ℝ) = m * e := by
    rw [show Int.mul (.ofNat m) e = (m : ℤ) * e from rfl]; push_cast; ring
  have et : ((Int.mul H e : ℤ) : ℝ) = H * e := by rw [show Int.mul H e = H * e from rfl]; push_cast; ring
  rw [ea] at a1 a2
  rw [et] at t1 t2
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = Aff.fl (Int.mul (.ofNat m) e) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = Aff.fl (Int.mul H e) := ⟨_, rfl⟩
  rw [← hA] at a1 a2 ⊢
  rw [← hB] at t1 t2 ⊢
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = m * w / 16777216 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = (H.natAbs * w + d * (e.natAbs + w)) / 16777216 := ⟨_, rfl⟩
  rw [← hX, ← hR]
  have x1 : (X : ℝ) * 16777216 ≤ m * w := by rw [hX]; exact_mod_cast Nat.div_mul_le_self _ _
  have x2 : (m : ℝ) * w ≤ X * 16777216 + 16777216 := by
    have : m * w ≤ X * 16777216 + 16777216 := by rw [hX]; omega
    exact_mod_cast this
  have r2 : |(H : ℝ)| * w + d * (|(e : ℝ)| + w) ≤ R * 16777216 + 16777216 := by
    have : H.natAbs * w + d * (e.natAbs + w) ≤ R * 16777216 + 16777216 := by rw [hR]; omega
    have : ((H.natAbs * w + d * (e.natAbs + w) : ℕ) : ℝ) ≤ ((R * 16777216 + 16777216 : ℕ) : ℝ) := Nat.cast_le.2 this
    push_cast [Nat.cast_natAbs] at this
    exact_mod_cast this
  have c1 : |((m : ℝ) * w / 16777216 - X) * ξ| ≤ 1 := by
    rw [abs_mul]; refine mul_le_one₀ ?_ (abs_nonneg _) hξ
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith
  have c2 : |((H : ℝ) * e / 16777216 - B) * τ| ≤ 1 := by
    rw [abs_mul]; refine mul_le_one₀ ?_ (abs_nonneg _) hτ
    rw [abs_le]; constructor <;> linarith
  have k' := key.trans r2
  rw [abs_le] at k' c1 c2 ⊢
  have e1 : φ * (e + w * ξ) / 16777216 - (A + ((Int.ofNat X : ℤ) : ℝ) * ξ + B * τ) =
      (φ * (e + w * ξ) - (m * e + m * w * ξ + H * e * τ)) / 16777216 + (m * e / 16777216 - A) + ((m : ℝ) * w / 16777216 - X) * ξ
        + ((H : ℝ) * e / 16777216 - B) * τ := by
    push_cast [Int.ofNat_eq_natCast]; ring
  rw [e1]
  have u1 : (φ * (e + w * ξ) - (m * e + m * w * ξ + H * e * τ)) / 16777216 ≤ R + 1 := by rw [div_le_iff₀ (by norm_num)]; linarith [k'.2]
  have u2 : -(R + 1 : ℝ) ≤ (φ * (e + w * ξ) - (m * e + m * w * ξ + H * e * τ)) / 16777216 := by rw [le_div_iff₀ (by norm_num)]; linarith [k'.1]
  push_cast
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

/-! ### The functions are convex or concave -/

/-- `|φ - secant through the ends, moved to the midpoint| ≤ gap at the midpoint`. -/
def Bent (f : ℝ → ℝ) (a b : ℝ) : Prop := ConvexOn ℝ (Set.Icc a b) f ∨ ConcaveOn ℝ (Set.Icc a b) f

theorem Bent.enc {f : ℝ → ℝ} {a b τ : ℝ} (hab : a ≤ b) (h : Bent f a b) (hτ : |τ| ≤ 1) :
    |f ((a + b) / 2 + (b - a) / 2 * τ) - (f ((a + b) / 2) + (f b - f a) / 2 * τ)| ≤ |(f a + f b) / 2 - f ((a + b) / 2)| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hτ
  rcases h with h | h
  · exact lemmaH1 hab h h1 h2
  · have := lemmaH1 hab h.neg h1 h2
    simp only [Pi.neg_apply] at this
    rw [← abs_neg, ← abs_neg ((f a + f b) / 2 - _)]
    convert this using 2 <;> ring

theorem conv_inv {a b : ℝ} (ha : 0 < a) : ConvexOn ℝ (Set.Icc a b) fun t => 1 / t := by
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq hpq => ?_⟩
  have x0 : 0 < x := ha.trans_le hx.1
  have y0 : 0 < y := ha.trans_le hy.1
  have d0 : 0 < p * x + q * y := by
    rcases hp.eq_or_lt with h | h
    · rw [← h, zero_add] at hpq; rw [← h, hpq]; linarith
    · have := mul_pos h x0; have := mul_nonneg hq y0.le; linarith
  simp only [smul_eq_mul]
  rw [mul_one_div, mul_one_div, div_add_div _ _ x0.ne' y0.ne', div_le_div_iff₀ d0 (mul_pos x0 y0)]
  have e : q = 1 - p := by linarith
  subst e
  nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x - y))]

end SquareCover.Sound

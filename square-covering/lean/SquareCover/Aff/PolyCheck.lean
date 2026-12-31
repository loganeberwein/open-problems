import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Rat.Cast.Order

/-! An exact test for `∑ₖ tᵏ (c₀ₖ + c₁ₖ q + c₂ₖ q²) ≤ 0` on `[a,b] × [0, 1/64]`, with its proof. -/

namespace SquareCover.Aff

/-- `∑ₖ tᵏ (c₀ₖ + c₁ₖ q + c₂ₖ q²)` (Horner form). -/
def evalP : List (ℤ × ℤ × ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: l, q, t => ((c.1 : ℝ) + c.2.1 * q + c.2.2 * q ^ 2) + t * evalP l q t

/-- The three Bernstein coefficients on `[a,b]` of a quadratic. -/
def bern (a b : ℚ) (c : ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ :=
  (c.1 + c.2.1 * a + c.2.2 * (a * a), c.1 + c.2.1 * ((a + b) / 2) + c.2.2 * (a * b), c.1 + c.2.1 * b + c.2.2 * (b * b))

/-- An upper bound `≥ 0` of `evalP` on the box. -/
def upper (a b : ℚ) : List (ℤ × ℤ × ℤ) → ℚ
  | [] => 0
  | c :: l => max 0 (max (bern a b c).1 (max (bern a b c).2.1 (bern a b c).2.2)) + upper a b l / 64

def nonpos3 (x : ℚ × ℚ × ℚ) : Bool := decide (x.1 ≤ 0) && decide (x.2.1 ≤ 0) && decide (x.2.2 ≤ 0)

def polyOK (a b : ℚ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => true
  | c :: l => decide (a ≤ b) && nonpos3 (bern a b c) && (match l with
    | [] => true
    | c' :: l' => let u := upper a b l' / 64; let x := bern a b c; let y := bern a b c'
      nonpos3 (x.1 + (y.1 + u) / 64, x.2.1 + (y.2.1 + u) / 64, x.2.2 + (y.2.2 + u) / 64))

theorem quad_le {a b q m c0 c1 c2 : ℝ} (h1 : a ≤ q) (h2 : q ≤ b) (hA : c0 + c1 * a + c2 * (a * a) ≤ m)
    (hM : c0 + c1 * ((a + b) / 2) + c2 * (a * b) ≤ m) (hB : c0 + c1 * b + c2 * (b * b) ≤ m) :
    c0 + c1 * q + c2 * q ^ 2 ≤ m := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · obtain rfl : a = q := le_antisymm h1 (h ▸ h2)
    nlinarith
  · have hd : 0 < (b - a) ^ 2 := by nlinarith
    have k1 := mul_le_mul_of_nonneg_left hA (sq_nonneg (b - q))
    have k2 := mul_le_mul_of_nonneg_left hM (by nlinarith : 0 ≤ 2 * ((b - q) * (q - a)))
    have k3 := mul_le_mul_of_nonneg_left hB (sq_nonneg (q - a))
    have e : (b - a) ^ 2 * (c0 + c1 * q + c2 * q ^ 2) = (b - q) ^ 2 * (c0 + c1 * a + c2 * (a * a)) +
        2 * ((b - q) * (q - a)) * (c0 + c1 * ((a + b) / 2) + c2 * (a * b)) + (q - a) ^ 2 * (c0 + c1 * b + c2 * (b * b)) := by ring
    have e2 : (b - a) ^ 2 * m = (b - q) ^ 2 * m + 2 * ((b - q) * (q - a)) * m + (q - a) ^ 2 * m := by ring
    exact le_of_mul_le_mul_left (by linarith) hd

theorem upper_nonneg (a b : ℚ) : ∀ l, 0 ≤ upper a b l
  | [] => le_refl _
  | c :: l => add_nonneg (le_max_left _ _) (div_nonneg (upper_nonneg a b l) (by norm_num))

theorem evalP_le_upper {a b : ℚ} {q t : ℝ} (h1 : (a : ℝ) ≤ q) (h2 : q ≤ b) (h3 : 0 ≤ t) (h4 : t ≤ 1 / 64) :
    ∀ l, evalP l q t ≤ (upper a b l : ℝ)
  | [] => by simp [evalP, upper]
  | c :: l => by
    have ih := evalP_le_upper h1 h2 h3 h4 l
    have hu : (0 : ℝ) ≤ upper a b l := by exact_mod_cast upper_nonneg a b l
    set M : ℚ := max 0 (max (bern a b c).1 (max (bern a b c).2.1 (bern a b c).2.2)) with hM
    have m1 : (bern a b c).1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have m2 : (bern a b c).2.1 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have m3 : (bern a b c).2.2 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hq : (c.1 : ℝ) + c.2.1 * q + c.2.2 * q ^ 2 ≤ (M : ℝ) :=
      quad_le h1 h2 (by exact_mod_cast m1) (by exact_mod_cast m2) (by exact_mod_cast m3)
    have ht : t * evalP l q t ≤ (upper a b l : ℝ) / 64 := by nlinarith
    simp only [evalP, upper]
    push_cast [← hM]
    linarith

theorem evalP_nonpos {a b : ℚ} {l : List (ℤ × ℤ × ℤ)} (h : polyOK a b l = true) {q t : ℝ} (h1 : (a : ℝ) ≤ q)
    (h2 : q ≤ b) (h3 : 0 ≤ t) (h4 : t ≤ 1 / 64) : evalP l q t ≤ 0 := by
  match l, h with
  | [], _ => simp [evalP]
  | [c], h =>
    simp only [polyOK, nonpos3, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, ⟨m1, m2⟩, m3⟩, -⟩ := h
    have hq : (c.1 : ℝ) + c.2.1 * q + c.2.2 * q ^ 2 ≤ 0 :=
      quad_le h1 h2 (by exact_mod_cast m1) (by exact_mod_cast m2) (by exact_mod_cast m3)
    simpa [evalP] using hq
  | c :: c' :: l', h =>
    simp only [polyOK, nonpos3, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, ⟨m1, m2⟩, m3⟩, ⟨n1, n2⟩, n3⟩ := h
    have hq : (c.1 : ℝ) + c.2.1 * q + c.2.2 * q ^ 2 ≤ 0 :=
      quad_le h1 h2 (by exact_mod_cast m1) (by exact_mod_cast m2) (by exact_mod_cast m3)
    have hu := evalP_le_upper h1 h2 h3 h4 l'
    have hu0 : (0 : ℝ) ≤ upper a b l' := by exact_mod_cast upper_nonneg a b l'
    have ht : t * evalP l' q t ≤ (upper a b l' : ℝ) / 64 := by nlinarith
    simp only [bern] at n1 n2 n3
    have n1' : ((c.1 + c.2.1 * a + c.2.2 * (a * a) + (c'.1 + c'.2.1 * a + c'.2.2 * (a * a) + upper a b l' / 64) / 64 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast n1
    have n2' : ((c.1 + c.2.1 * ((a + b) / 2) + c.2.2 * (a * b) + (c'.1 + c'.2.1 * ((a + b) / 2) + c'.2.2 * (a * b) + upper a b l' / 64) / 64 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast n2
    have n3' : ((c.1 + c.2.1 * b + c.2.2 * (b * b) + (c'.1 + c'.2.1 * b + c'.2.2 * (b * b) + upper a b l' / 64) / 64 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast n3
    push_cast at n1' n2' n3'
    have hs := quad_le (m := 0) (c0 := (c.1 : ℝ) + (c'.1 + (upper a b l' : ℝ) / 64) / 64) (c1 := (c.2.1 : ℝ) + c'.2.1 / 64)
      (c2 := (c.2.2 : ℝ) + c'.2.2 / 64) h1 h2 (by linarith) (by linarith) (by linarith)
    set X := (c.1 : ℝ) + c.2.1 * q + c.2.2 * q ^ 2 with hX
    set Y := (c'.1 : ℝ) + c'.2.1 * q + c'.2.2 * q ^ 2 + (upper a b l' : ℝ) / 64 with hY
    have hs' : X + Y / 64 ≤ 0 := by rw [hX, hY]; linarith
    have key : X + t * Y ≤ 0 := by
      have : X + t * Y = (1 - 64 * t) * X + 64 * t * (X + Y / 64) := by ring
      rw [this]; nlinarith
    have : evalP (c :: c' :: l') q t = X + t * ((c'.1 : ℝ) + c'.2.1 * q + c'.2.2 * q ^ 2 + t * evalP l' q t) := by
      simp [evalP, hX]
    rw [this]
    nlinarith

end SquareCover.Aff

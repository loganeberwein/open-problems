import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The two algebraic steps of Theorem K (19 squares, Section K of the notes). -/

namespace SquareCover.Nineteen

/-- **Lemma K1.** Four slabs `l i ≤ x + y T i ≤ l i + w i` cover `[0,L]` in this order at the heights `0` and `p`;
the first contains `(0,0)`, `(0,vA)`, the last `(L,0)`, `(L,vB)`. -/
theorem lemmaK1 {L p vA vB : ℝ} {l T w : Fin 4 → ℝ}
    (a0 : l 0 ≤ 0) (a1 : l 0 - vA * T 0 ≤ 0) (b0 : L ≤ l 3 + w 3) (b1 : L ≤ l 3 - vB * T 3 + w 3)
    (h0 : ∀ j : Fin 3, l j.succ ≤ l j.castSucc + w j.castSucc)
    (hp : ∀ j : Fin 3, l j.succ - p * T j.succ ≤ l j.castSucc - p * T j.castSucc + w j.castSucc) :
    vA * max 0 (-T 0) + vB * max 0 (T 3) + p * (max 0 (T 0 - T 1) + max 0 (T 1 - T 2) + max 0 (T 2 - T 3)) ≤
      w 0 + w 1 + w 2 + w 3 - L := by
  have e0 := h0 0; have e1 := h0 1; have e2 := h0 2
  have f0 := hp 0; have f1 := hp 1; have f2 := hp 2
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two, Fin.castSucc_one,
    show (Fin.succ 2 : Fin 4) = 3 from rfl, show (Fin.castSucc 2 : Fin 4) = 2 from rfl] at e0 e1 e2 f0 f1 f2
  have A : l 0 ≤ -(vA * max 0 (-T 0)) := by
    rcases le_total 0 (-T 0) with g | g
    · rw [max_eq_right g]; linarith
    · rw [max_eq_left g]; linarith
  have B : L + vB * max 0 (T 3) ≤ l 3 + w 3 := by
    rcases le_total 0 (T 3) with g | g
    · rw [max_eq_right g]; linarith
    · rw [max_eq_left g]; linarith
  have J : ∀ x y s t c : ℝ, y ≤ x + c → y - p * t ≤ x - p * s + c → y ≤ x + c - p * max 0 (s - t) := by
    intro x y s t c h1 h2
    rcases le_total 0 (s - t) with g | g
    · rw [max_eq_right g]; linarith
    · rw [max_eq_left g]; linarith
  have j0 := J _ _ _ _ _ e0 f0
  have j1 := J _ _ _ _ _ e1 f1
  have j2 := J _ _ _ _ _ e2 f2
  linarith

/-- The total descent of `0, T₀, T₁, T₂, T₃, 0` is at least `|Tᵢ|`. -/
theorem descent (T : Fin 4 → ℝ) (i : Fin 4) :
    |T i| ≤ max 0 (-T 0) + max 0 (T 3) + (max 0 (T 0 - T 1) + max 0 (T 1 - T 2) + max 0 (T 2 - T 3)) := by
  have a := le_max_left 0 (-T 0); have a' := le_max_right 0 (-T 0)
  have b := le_max_left 0 (T 3); have b' := le_max_right 0 (T 3)
  have c := le_max_left 0 (T 0 - T 1); have c' := le_max_right 0 (T 0 - T 1)
  have d := le_max_left 0 (T 1 - T 2); have d' := le_max_right 0 (T 1 - T 2)
  have e := le_max_left 0 (T 2 - T 3); have e' := le_max_right 0 (T 2 - T 3)
  rw [abs_le]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith

/-- **Lemma K2, main case.** Area of the tip of a unit square above height `H` when `σ = c + s`:
`(σ - H)² / (2 s c) ≤ 1/4` for `H = 1/2 + √2 - 1`-type values; here in the form used, with `2 s c = σ² - 1`. -/
theorem tip_quarter {σ r H : ℝ} (hr : r ^ 2 = 2) (hr0 : 0 < r) (hH : H = r - 1 / 2) (h1 : 131 / 100 ≤ σ) (h2 : σ ≤ r) :
    (σ - H) ^ 2 ≤ (σ ^ 2 - 1) / 4 := by
  have b1 : r < 1415 / 1000 := by nlinarith
  have b2 : 1414 / 1000 < r := by nlinarith
  have h3 : 0 ≤ r - σ := by linarith
  subst hH
  nlinarith [mul_nonneg h3 (by linarith : 0 ≤ σ - 131 / 100)]

end SquareCover.Nineteen

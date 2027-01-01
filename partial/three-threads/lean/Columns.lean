/-
Theorem 3.5 for shapes with at most three columns, by the transpose symmetry.

`ppCount μ m` counts the fillings of the Young diagram `μ` with `0, …, m` that weakly increase along
rows and columns (the order polynomial of the shape at `m + 1`). It does not change under
transposition. What is not proved here is the classical determinant formula: that for `μ` with row
lengths `l` the count `ppCount μ m` equals `omega l m`. It appears as the hypothesis `hdet`.
-/
import ThreeRows
import Mathlib.Combinatorics.Young.YoungDiagram

open Polynomial Finset

namespace NaturalDescents

/-- fillings of `μ` with `0, …, m`, weakly increasing along rows and columns -/
noncomputable def ppCount (μ : YoungDiagram) (m : ℕ) : ℕ :=
  Nat.card {f : μ.cells → Fin (m + 1) // Monotone f}

/-- swapping coordinates, as an order isomorphism from the cells of the transpose -/
def transposeCells (μ : YoungDiagram) : μ.transpose.cells ≃o μ.cells where
  toFun c := ⟨c.1.swap, by
    have h : c.1 ∈ μ.transpose := c.2
    exact YoungDiagram.mem_transpose.1 h⟩
  invFun c := ⟨c.1.swap, by
    have h : c.1.swap ∈ μ.transpose := YoungDiagram.mem_transpose.2 (by
      rw [Prod.swap_swap]; exact c.2)
    exact h⟩
  left_inv c := Subtype.ext (Prod.swap_swap _)
  right_inv c := Subtype.ext (Prod.swap_swap _)
  map_rel_iff' := by
    intro a b
    exact Prod.swap_le_swap

theorem ppCount_transpose (μ : YoungDiagram) (m : ℕ) : ppCount μ.transpose m = ppCount μ m := by
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1 ∘ (transposeCells μ).symm, f.2.comp (transposeCells μ).symm.monotone⟩
      invFun := fun f => ⟨f.1 ∘ transposeCells μ, f.2.comp (transposeCells μ).monotone⟩
      left_inv := fun f => Subtype.ext (funext fun c => by simp)
      right_inv := fun f => Subtype.ext (funext fun c => by simp) }

/-- **Theorem 3.5**, at most three columns: if the shape `μ` with (at most three) row lengths `l`
satisfies the determinant formula, then the numerator for the transposed shape has only real zeros. -/
theorem three_columns (μ : YoungDiagram) (l : Fin 3 → ℕ) (hl : Antitone l)
    (hdet : ∀ m, (ppCount μ m : ℤ) = omega l m) (P : ℤ[X])
    (hP : IsNumerator (∑ i, l i) (fun m => (ppCount μ.transpose m : ℤ)) P) :
    (P.map (Int.castRingHom ℝ)).Splits := by
  refine three_rows l hl P ?_
  have e : (fun m => (ppCount μ.transpose m : ℤ)) = omega l := by
    funext m
    rw [ppCount_transpose, hdet]
  rwa [e] at hP

end NaturalDescents

#print axioms NaturalDescents.ppCount_transpose
#print axioms NaturalDescents.three_columns

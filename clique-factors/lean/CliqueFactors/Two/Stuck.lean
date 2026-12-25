import CliqueFactors.Two.Final
import Mathlib.Data.Fintype.Fin

/-!
# Three deficient vertices: a stuck rooted colouring for `r = 4`, `m = 4`

The complement degrees are `6, 5, 4` and `3`.  The root is `S = {0, 1, 2}`; vertex `5` is the only
vertex outside `S` without a neighbour in `S`.  The second accessible class starts as `{3, 4, 5, 6}`
and contains both other high vertices.  No solo exchange makes a third class
accessible.
-/

namespace CliqueFactors.Stuck

open Finset

/-- the adjacency matrix as a number: bit `16 a + b` is set when `ab` is an edge. The edges are
0-4 0-6 0-12 0-13 0-14 0-15 1-3 1-10 1-11 2-7 2-8 2-9 3-7 3-8 3-9 3-13 4-10 4-12 4-14 5-7 5-8 5-12
6-11 6-15 9-13 10-14 11-15. -/
def adj (a b : Fin 16) : Bool :=
  Nat.testBit 3733375913395533871539502371902757578870469237073214505694841382109469798480 (16 * a.val + b.val)

def F : SimpleGraph (Fin 16) where
  Adj a b := adj a b = true
  symm := by constructor; decide +kernel
  loopless := by constructor; decide +kernel

instance : DecidableRel F.Adj := fun a b => inferInstanceAs (Decidable (adj a b = true))

/-- the root -/
def S : Finset (Fin 16) := {0, 1, 2}

/-- the property kept by an exchange: `X` contains `5`, is independent, and dominates the vertices
outside `S` and `X` -/
def Inv (X : Finset (Fin 16)) : Prop :=
  5 ∈ X ∧ (∀ a ∈ X, ∀ b ∈ X, ¬ F.Adj a b) ∧ ∀ v, v ∉ S → v ∉ X → ∃ x ∈ X, F.Adj v x

theorem degrees : F.degree 0 = 6 ∧ F.degree 3 = 5 ∧ F.degree 4 = 4 ∧
    ∀ v, v ≠ 0 → v ≠ 3 → v ≠ 4 → F.degree v ≤ 3 := by decide +kernel

/-- `5` is the only vertex outside `S` with no neighbour in `S` -/
theorem root_dom : ∀ v, v ∉ S → ((∀ s ∈ S, ¬ F.Adj v s) ↔ v = 5) := by decide +kernel

/-- list form of the invariant for a class `{a, b, 5, d}` -/
theorem inv_of (a b d : Fin 16)
    (h1 : ∀ x ∈ [a, b, 5, d], ∀ y ∈ [a, b, 5, d], adj x y = false)
    (h2 : ∀ v : Fin 16, (v ∈ [0, 1, 2] ∨ v ∈ [a, b, 5, d]) ∨
      (adj v a || adj v b || adj v 5 || adj v d) = true) : Inv {a, b, 5, d} := by
  refine ⟨by simp, fun x hx y hy h => ?_, fun v hv hvX => ?_⟩
  · have := h1 x (by simpa using hx) y (by simpa using hy)
    rw [show adj x y = true from h] at this
    exact Bool.noConfusion this
  · rcases h2 v with (h | h) | h
    · exact absurd (by simpa [S] using h) hv
    · exact absurd (by simpa using h) hvX
    · simp only [Bool.or_eq_true] at h
      rcases h with ((h | h) | h) | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩
      · exact ⟨5, by simp, h⟩
      · exact ⟨d, by simp, h⟩

/-- the starting classes: `S`, `{3,4,5,6}`, and classes of sizes 5 and 4; all independent -/
theorem start : Inv {3, 4, 5, 6} ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) ∧
    (∀ a ∈ ({7, 8, 9, 10, 11} : Finset (Fin 16)), ∀ b ∈ ({7, 8, 9, 10, 11} : Finset (Fin 16)),
      ¬ F.Adj a b) ∧
    ∀ a ∈ ({12, 13, 14, 15} : Finset (Fin 16)), ∀ b ∈ ({12, 13, 14, 15} : Finset (Fin 16)),
      ¬ F.Adj a b :=
  ⟨inv_of 3 4 6 (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- neighbours in `{3,4,5,6}` of the vertices outside both classes -/
theorem table : ∀ y : Fin 16, (y ∈ S ∨ y ∈ ({3, 4, 5, 6} : Finset (Fin 16))) ∨
    ((adj y 3 && adj y 5) || (adj y 4 && adj y 5)) = true ∨
    ((y = 9 ∨ y = 13) ∧ adj y 3 = true) ∨ ((y = 10 ∨ y = 14) ∧ adj y 4 = true) ∨
    ((y = 11 ∨ y = 15) ∧ adj y 6 = true) := by
  decide +kernel

/-- **No solo exchange helps.** Exchanging any `y` with its only neighbour `z` in the second class
leaves a class with the same properties: every vertex outside the two classes still has a neighbour
in it, so no third class becomes accessible, however the rest is recoloured. -/
theorem no_exchange (y z : Fin 16) (hy : y ∉ S) (hyX : y ∉ ({3, 4, 5, 6} : Finset (Fin 16)))
    (hz : z ∈ ({3, 4, 5, 6} : Finset (Fin 16)))
    (h : ∀ x ∈ ({3, 4, 5, 6} : Finset (Fin 16)), F.Adj y x ↔ x = z) :
    Inv (insert y (({3, 4, 5, 6} : Finset (Fin 16)).erase z)) := by
  have at3 : adj y 3 = true → 3 = z := fun e => (h 3 (by simp)).1 e
  have at4 : adj y 4 = true → 4 = z := fun e => (h 4 (by simp)).1 e
  have at5 : adj y 5 = true → 5 = z := fun e => (h 5 (by simp)).1 e
  have at6 : adj y 6 = true → 6 = z := fun e => (h 6 (by simp)).1 e
  have h1 : (y = 9 ∧ z = 3) ∨ (y = 13 ∧ z = 3) ∨ (y = 10 ∧ z = 4) ∨ (y = 14 ∧ z = 4) ∨
      (y = 11 ∧ z = 6) ∨ (y = 15 ∧ z = 6) := by
    rcases table y with (e | e) | e | ⟨e | e, e'⟩ | ⟨e | e, e'⟩ | ⟨e | e, e'⟩
    · exact absurd e hy
    · exact absurd e hyX
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at e
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact absurd ((at3 e1).trans (at5 e2).symm) (by decide)
      · exact absurd ((at4 e1).trans (at5 e2).symm) (by decide)
    · exact Or.inl ⟨e, (at3 e').symm⟩
    · exact Or.inr (Or.inl ⟨e, (at3 e').symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, (at4 e').symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, (at4 e').symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, (at6 e').symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, (at6 e').symm⟩))))
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show insert (9 : Fin 16) (({3, 4, 5, 6} : Finset (Fin 16)).erase 3) = {9, 4, 5, 6} by
      decide +kernel]
    exact inv_of 9 4 6 (by decide +kernel) (by decide +kernel)
  · rw [show insert (13 : Fin 16) (({3, 4, 5, 6} : Finset (Fin 16)).erase 3) = {13, 4, 5, 6} by
      decide +kernel]
    exact inv_of 13 4 6 (by decide +kernel) (by decide +kernel)
  · rw [show insert (10 : Fin 16) (({3, 4, 5, 6} : Finset (Fin 16)).erase 4) = {3, 10, 5, 6} by
      decide +kernel]
    exact inv_of 3 10 6 (by decide +kernel) (by decide +kernel)
  · rw [show insert (14 : Fin 16) (({3, 4, 5, 6} : Finset (Fin 16)).erase 4) = {3, 14, 5, 6} by
      decide +kernel]
    exact inv_of 3 14 6 (by decide +kernel) (by decide +kernel)
  · rw [show insert (11 : Fin 16) (({3, 4, 5, 6} : Finset (Fin 16)).erase 6) = {3, 4, 5, 11} by
      decide +kernel]
    exact inv_of 3 4 11 (by decide +kernel) (by decide +kernel)
  · rw [show insert (15 : Fin 16) (({3, 4, 5, 6} : Finset (Fin 16)).erase 6) = {3, 4, 5, 15} by
      decide +kernel]
    exact inv_of 3 4 15 (by decide +kernel) (by decide +kernel)

/-- the graph itself is not a counterexample: these four classes of size 4 are an equitable colouring,
and one of them contains `S` -/
theorem colourable : ∀ C ∈ ([[0, 1, 2, 5], [3, 6, 10, 12], [4, 7, 9, 11], [8, 13, 14, 15]] :
    List (List (Fin 16))), ∀ a ∈ C, ∀ b ∈ C, adj a b = false := by decide +kernel

end CliqueFactors.Stuck

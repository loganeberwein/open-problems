import Hypergraph5.Theorems
import Hypergraph5.Small
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Target 2: the extremal example `F`, sharpness, and `θ₃,₅ = 3/10`
-/

namespace Hypergraph

/-- the six-edge 3-regular hypergraph on the vertices `0, …, 9` -/
def F : Hypergraph where
  V := Finset.range 10
  E := {{2, 3, 4, 6, 9}, {0, 1, 2, 4, 7}, {1, 3, 6, 7, 8}, {0, 4, 5, 6, 8},
        {2, 5, 7, 8, 9}, {0, 1, 3, 5, 9}}
  subset := by decide
  uniform := by decide

/-- vertex `i` lies in edge `j` iff the digit `j` occurs in the `i`-th triple -/
def Ftriples : List (List ℕ) :=
  [[2,4,6], [2,3,6], [1,2,5], [1,3,6], [1,2,4], [4,5,6], [1,3,4], [2,3,5], [3,4,5], [1,5,6]]

theorem F_edges_eq_labelClasses :
    F.E = (Finset.Icc 1 6).image
      (fun j => (Finset.range 10).filter (fun i => j ∈ Ftriples.getD i [])) := by
  decide

theorem F_uniform : ∀ e ∈ F.E, e.card = 5 := F.uniform

theorem F_regular : ∀ v ∈ F.V, F.deg v = 3 := by decide

theorem F_card_V : F.V.card = 10 := by decide

theorem F_card_E : F.E.card = 6 := by decide

theorem F_τ : F.τ = 3 := by
  refine le_antisymm ?_ (three_le_τ (by decide) (by decide))
  have h : F.IsTransversal {4, 3, 5} := by decide
  exact τ_le h

theorem F_connected : F.Connected :=
  connected_of_hub (f := {2, 3, 4, 6, 9}) (by decide) (by decide) (by decide)

/-- equality in Theorem 1 -/
theorem F_theorem1_sharp : 18 * F.τ = 3 * F.V.card + 4 * F.E.card := by
  rw [F_τ, F_card_V, F_card_E]

/-- equality in Corollary 2 -/
theorem F_corollary2_sharp : 10 * F.τ = 3 * F.V.card := by rw [F_τ, F_card_V]

/-- the values `τ/n` of nonempty 3-regular 5-uniform hypergraphs -/
def ratios3 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 3) ∧
    r = (H.τ : ℝ) / H.V.card}

theorem isGreatest_ratios3 : IsGreatest ratios3 (3 / 10) := by
  constructor
  · refine ⟨F, by decide, F_regular, ?_⟩
    rw [F_τ, F_card_V]
    norm_num
  · rintro r ⟨H, hne, h3, rfl⟩
    have h := corollary2 H h3
    have hn : (0 : ℝ) < H.V.card := by exact_mod_cast hne.card_pos
    rw [div_le_iff₀ hn]
    have h' : (10 : ℝ) * H.τ ≤ 3 * H.V.card := by exact_mod_cast h
    linarith

/-- `θ₃,₅ = 3/10` -/
theorem theta35 : sSup ratios3 = 3 / 10 := isGreatest_ratios3.csSup_eq

/-- an 8-vertex, 3-edge hypergraph -/
def G8 : Hypergraph where
  V := Finset.range 8
  E := {{0, 1, 2, 3, 4}, {0, 1, 5, 6, 7}, {2, 3, 5, 6, 7}}
  subset := by decide
  uniform := by decide

theorem G8_τ : G8.τ = 2 := by
  refine le_antisymm ?_ (two_le_τ (by decide) (by decide))
  have h : G8.IsTransversal {0, 2} := by decide
  exact τ_le h

theorem G8_theorem1_sharp : 18 * G8.τ = 3 * G8.V.card + 4 * G8.E.card := by
  have h1 : G8.V.card = 8 := by decide
  have h2 : G8.E.card = 3 := by decide
  rw [G8_τ, h1, h2]

end Hypergraph

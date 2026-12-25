import Hypergraph5.UniformBasic
import Hypergraph5.Target15
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Target 21: the lower bound `θ₃,₇ ≥ 3/14`, and the statements `Furedi` and
`HY_Thm9_consequence`. Both are proved: `furedi_three` in `Furedi.lean` and `hy_thm9_consequence` in
`Theta6.lean`. The resulting upper bound is in `Theta37Bound.lean`.
-/

/-- **Henning–Yeo, consequence of their Theorem 9** (proved in `Theta6.lean`): every 6-uniform hypergraph
with maximum degree at most 3 satisfies `6 τ ≤ n + m`. -/
def HY_Thm9_consequence : Prop :=
  ∀ H : HypergraphK 6, H.maxDeg ≤ 3 → 6 * H.τ ≤ H.V.card + H.E.card

/-- **Füredi's theorem for 3-uniform multi-hypergraphs** (proved in `Theta6.lean`): there is a matching of
size at least `3/7` times any fractional matching, hence at least `3/7` of the fractional matching
number. The hyperedges are `t i`, indexed by a finite type, so repetitions are allowed. -/
def Furedi : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → Finset (Finset ℕ)),
    (∀ i, (t i).card = 3) → ∀ w : ι → ℚ, (∀ i, 0 ≤ w i) →
      (∀ v, ∑ i ∈ Finset.univ.filter (fun i => v ∈ t i), w i ≤ 1) →
      ∃ M : Finset ι, (M : Set ι).PairwiseDisjoint t ∧ 3 * ∑ i, w i ≤ 7 * (M.card : ℚ)

namespace HypergraphK

open Finset

/-- the ratios `τ / n` of the nonempty 3-regular 7-uniform hypergraphs -/
def ratios37 : Set ℝ :=
  {r | ∃ H : HypergraphK 7, H.V.Nonempty ∧ H.IsRegular 3 ∧ r = H.τ / H.V.card}

theorem sharp37 : ∃ H : HypergraphK 7, H.V.card = 14 ∧ H.IsRegular 3 ∧ H.τ = 3 :=
  ⟨Fodd 1, Fodd_card_V 1, Fodd_regular 1, Fodd_one_τ⟩

theorem bddAbove_ratios37 : BddAbove ratios37 := by
  refine ⟨1, fun r ⟨H, hV, _, hr⟩ => ?_⟩
  have h : H.τ ≤ H.V.card := by
    unfold τ
    exact Finset.min'_le _ _ (mem_insert_self _ _)
  rw [hr, div_le_one (by exact_mod_cast card_pos.2 hV)]
  exact_mod_cast h

/-- the lower bound `θ₃,₇ ≥ 3/14` (unconditional) -/
theorem theta37_ge : (3 : ℝ) / 14 ≤ sSup ratios37 := by
  obtain ⟨H, hV, hreg, hτ⟩ := sharp37
  refine le_csSup bddAbove_ratios37 ⟨H, card_pos.1 (by omega), hreg, ?_⟩
  rw [hτ, hV]; norm_num

end HypergraphK

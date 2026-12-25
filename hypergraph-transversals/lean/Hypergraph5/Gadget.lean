import Hypergraph5.Critical

/-!
# The excess Ψ and the gadget lemma
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- Ψ(H) = 3n + 4m − 18τ -/
def Ψ (H : Hypergraph) : ℤ := 3 * H.V.card + 4 * H.E.card - 18 * H.τ

/-- Ψ is additive over a partition into closed sets -/
theorem IsPartition.sum_Ψ {P : Finset (Finset ℕ)} (hP : H.IsPartition P) :
    ∑ C ∈ P, (H.restrict C).Ψ = H.Ψ := by
  simp only [Ψ, restrict_V, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hP.sum_card_V, ← hP.sum_card_E, ← hP.sum_τ]
  push_cast
  rfl

/-- The gadget lemma. -/
theorem gadget {G : Hypergraph} (hcrit : G.Critical) (hcov : ∀ w ∈ G.V, ∃ e ∈ G.E, w ∈ e)
    (IH : ∀ G' : Hypergraph, G'.V.card + G'.E.card ≤ G.V.card + G.E.card + 5 → 0 ≤ G'.Ψ)
    {μ : ℕ} (hμ2 : 2 ≤ μ) (hμ5 : μ ≤ 5) (hΨ : G.Ψ + 5 - 3 * μ < 0)
    {A B : Finset ℕ} (hA : A ⊆ G.V) (hB : B ⊆ G.V) (hAc : μ ≤ A.card) (hBc : μ ≤ B.card) :
    ∃ T, G.MinT T ∧ (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty := by
  by_contra hno
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.2 fun w hwA hwB => hno ?_
    obtain ⟨e, he, hwe⟩ := hcov w (hA hwA)
    obtain ⟨T, hT, hwT⟩ := lemmaA hcrit he hwe
    exact ⟨T, hT, ⟨w, Finset.mem_inter.2 ⟨hwT, hwA⟩⟩, ⟨w, Finset.mem_inter.2 ⟨hwT, hwB⟩⟩⟩
  obtain ⟨A', hA', hA'c⟩ := Finset.exists_subset_card_eq hAc
  obtain ⟨B', hB', hB'c⟩ := Finset.exists_subset_card_eq hBc
  set X : Finset ℕ := (Finset.range (5 - μ)).map (addLeftEmbedding (G.V.sup id + 1)) with hXdef
  have hXc : X.card = 5 - μ := by rw [hXdef, Finset.card_map, Finset.card_range]
  have hXV : Disjoint G.V X := by
    refine Finset.disjoint_left.2 fun x hx hxX => ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_map.1 hxX
    have : id x ≤ G.V.sup id := Finset.le_sup hx
    simp only [addLeftEmbedding_apply] at hi
    simp only [id] at this
    omega
  have hcard5 : ∀ S : Finset ℕ, S ⊆ G.V → S.card = μ → (S ∪ X).card = 5 := by
    intro S hS hSc
    rw [Finset.card_union_of_disjoint (hXV.mono_left hS), hSc, hXc]
    omega
  let G' : Hypergraph :=
    { V := G.V ∪ X
      E := insert (A' ∪ X) (insert (B' ∪ X) G.E)
      subset := by
        intro e he
        simp only [Finset.mem_insert] at he
        rcases he with rfl | rfl | he
        · exact Finset.union_subset_union_left (hA'.trans hA)
        · exact Finset.union_subset_union_left (hB'.trans hB)
        · exact (G.subset e he).trans Finset.subset_union_left
      uniform := by
        intro e he
        simp only [Finset.mem_insert] at he
        rcases he with rfl | rfl | he
        · exact hcard5 _ (hA'.trans hA) hA'c
        · exact hcard5 _ (hB'.trans hB) hB'c
        · exact G.uniform e he }
  have hVc : G'.V.card = G.V.card + (5 - μ) := by
    show (G.V ∪ X).card = _
    rw [Finset.card_union_of_disjoint hXV, hXc]
  have hEc : G'.E.card ≤ G.E.card + 2 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hτ : G.τ + 1 ≤ G'.τ := by
    refine le_τ fun T hT => ?_
    have htr : G.IsTransversal (T ∩ G.V) := by
      refine ⟨Finset.inter_subset_right, fun e he => ?_⟩
      obtain ⟨x, hx⟩ := hT.2 e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_inter.2 ⟨hx.2, G.subset e he hx.1⟩⟩⟩
    have h1 := τ_le htr
    by_contra hlt
    have h2 : T ∩ G.V = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [h2] at htr h1
    have hTV : T ⊆ G.V := htr.1
    have hmeet : ∀ S S' : Finset ℕ, S' ⊆ S → S' ∪ X ∈ G'.E → (T ∩ S).Nonempty := by
      intro S S' hS h
      obtain ⟨x, hx⟩ := hT.2 _ h
      rw [Finset.mem_inter, Finset.mem_union] at hx
      rcases hx.1 with h | h
      · exact ⟨x, Finset.mem_inter.2 ⟨hx.2, hS h⟩⟩
      · exact absurd h (Finset.disjoint_left.1 hXV (hTV hx.2))
    exact hno ⟨T, ⟨htr, by omega⟩, hmeet A A' hA' (Finset.mem_insert_self _ _),
      hmeet B B' hB' (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  have h0 := IH G' (by omega)
  simp only [Ψ] at h0 hΨ
  omega

end Hypergraph

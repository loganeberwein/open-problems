import Hypergraph5.Target10
import Hypergraph5.Target4Sup

/-!
# Target 11 (Theorem D): every 5-uniform hypergraph satisfies `288 τ ≤ 51 n + 59 m`

Brooks' theorem is not needed.  A connected component with a vertex of degree at most 3 gives
the greedy construction one unit of slack; a 4-regular component is handled by
`exists_indep_sixteen`.
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- connected, `Δ ≤ 4`, some vertex of degree at most 3: independent degree-4 vertices with
`n₄ ≤ 16 |X|` -/
theorem exists_indep4_low (hcon : H.Connected) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4)
    (hlow : ∃ v ∈ H.V, H.deg v ≤ 3) :
    ∃ X ⊆ H.V.filter (fun v => H.deg v = 4), H.Indep X ∧ H.n4 ≤ 16 * X.card := by
  classical
  unfold n4
  set D := H.V.filter (fun v => H.deg v = 4) with hD
  let S : Finset ℕ → Finset ℕ := fun X => X.biUnion H.star
  let low : Finset ℕ → Finset ℕ := fun X => (S X).filter (fun v => H.deg v ≤ 3)
  let Good : Finset ℕ → Prop := fun X => H.Indep X ∧ (S X).card ≤ 16 * X.card + (low X).card
  have hne : (D.powerset.filter Good).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_, ?_⟩⟩
    · intro x hx; simp at hx
    · simp [S]
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hX
  obtain ⟨hXD, hXi, hXc⟩ := hX
  refine ⟨X, hXD, hXi, ?_⟩
  have hSV : ∀ Y ⊆ D, S Y ⊆ H.V := by
    intro Y _ y hy
    obtain ⟨x, _, hyx⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨e, he, hye⟩ := Finset.mem_biUnion.1 hyx
    exact H.subset e (Finset.mem_filter.1 he).1 hye
  have hcov : D ⊆ S X := by
    by_contra hcov
    set B := D \ S X with hB
    have hBne : B.Nonempty := Finset.sdiff_nonempty.2 hcov
    have hBV : B ⊆ H.V := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have hncl : ¬ H.Closed B := by
      intro hcl
      have hBeq := (connected_iff.1 hcon).2 B hBV hBne hcl
      obtain ⟨v, hv, hd⟩ := hlow
      have hvB : v ∈ B := hBeq.symm ▸ hv
      have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hvB).1).2
      omega
    obtain ⟨e, he, w, z, hwe, hze, hwB, hzB⟩ : ∃ e ∈ H.E, ∃ w z, w ∈ e ∧ z ∈ e ∧ w ∈ B ∧
        z ∉ B := by
      unfold Closed at hncl
      push Not at hncl
      obtain ⟨e, he, h1, h2⟩ := hncl
      obtain ⟨w, hwe, hwB⟩ := Finset.not_disjoint_iff.1 h2
      obtain ⟨z, hze, hzB⟩ := Finset.not_subset.1 h1
      exact ⟨e, he, w, z, hwe, hze, hwB, hzB⟩
    obtain ⟨hwD, hwS⟩ := Finset.mem_sdiff.1 hwB
    have hwd : H.deg w = 4 := (Finset.mem_filter.1 hwD).2
    have hzstar : z ∈ H.star w :=
      Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hwe⟩, hze⟩
    have hwX : w ∉ X := by
      intro h
      exact hwS (Finset.mem_biUnion.2 ⟨w, h, Finset.mem_biUnion.2
        ⟨e, Finset.mem_filter.2 ⟨he, hwe⟩, hwe⟩⟩)
    have hind : H.Indep (insert w X) := by
      have key : ∀ x ∈ X, ∀ f ∈ H.E, x ∈ f → w ∈ f → False := by
        intro x hx f hf hxf hwf
        exact hwS (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2
          ⟨f, Finset.mem_filter.2 ⟨hf, hxf⟩, hwf⟩⟩)
      intro x hx y hy f hf hxf hyf
      rcases Finset.mem_insert.1 hx with h | h <;> rcases Finset.mem_insert.1 hy with h' | h'
      · rw [h, h']
      · exact (key y h' f hf hyf (h ▸ hxf)).elim
      · exact (key x h f hf hxf (h' ▸ hyf)).elim
      · exact hXi x h y h' f hf hxf hyf
    have hSins : S (insert w X) = H.star w ∪ S X := Finset.biUnion_insert
    have hcard := Finset.card_insert_of_notMem hwX
    have h1 : (H.star w).card ≤ 17 := by
      have := H.card_star_le w
      omega
    have h2 := Finset.card_union_add_card_inter (H.star w) (S X)
    have hlowm : low X ⊆ low (insert w X) :=
      Finset.filter_subset_filter _ (by rw [hSins]; exact Finset.subset_union_right)
    have hc : (S (insert w X)).card ≤ 16 * (insert w X).card + (low (insert w X)).card := by
      by_cases hzS : z ∈ S X
      · have h3 : 0 < (H.star w ∩ S X).card :=
          Finset.card_pos.2 ⟨z, Finset.mem_inter.2 ⟨hzstar, hzS⟩⟩
        have h4' := Finset.card_le_card hlowm
        rw [hSins] at *
        omega
      · have hzV : z ∈ H.V := H.subset e he hze
        have hzd : H.deg z ≤ 3 := by
          have h5 := h4 z hzV
          have : H.deg z ≠ 4 := fun h =>
            hzB (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hzV, h⟩, hzS⟩)
          omega
        have hzlow : z ∈ low (insert w X) := Finset.mem_filter.2
          ⟨by rw [hSins]; exact Finset.mem_union_left _ hzstar, hzd⟩
        have hzlow' : z ∉ low X := fun h => hzS (Finset.mem_filter.1 h).1
        have h4' := Finset.card_le_card (Finset.insert_subset hzlow hlowm)
        rw [Finset.card_insert_of_notMem hzlow'] at h4'
        rw [hSins] at *
        omega
    have := hmax (insert w X) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
      (Finset.insert_subset hwD hXD), hind, hc⟩)
    omega
  have hdisj : Disjoint D (low X) := by
    refine Finset.disjoint_left.2 fun a ha hb => ?_
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 hb).2
    omega
  have := Finset.card_le_card (Finset.union_subset hcov (Finset.filter_subset _ _ : low X ⊆ S X))
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

/-- Theorem D for connected hypergraphs of maximum degree at most 4 -/
theorem theoremD_connected (H : Hypergraph) (hcon : H.Connected)
    (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) : 288 * H.τ ≤ 51 * H.V.card + 59 * H.E.card := by
  obtain ⟨X, hXV, hXi, hXd, hXc⟩ : ∃ X ⊆ H.V, H.Indep X ∧ (∀ x ∈ X, H.deg x = 4) ∧
      H.n4 ≤ 16 * X.card := by
    by_cases hlow : ∃ v ∈ H.V, H.deg v ≤ 3
    · obtain ⟨X, hX, hXi, hXc⟩ := exists_indep4_low hcon h4 hlow
      exact ⟨X, hX.trans (Finset.filter_subset _ _), hXi,
        fun x hx => (Finset.mem_filter.1 (hX hx)).2, hXc⟩
    · have hreg : ∀ v ∈ H.V, H.deg v = 4 := fun v hv => by
        have h1 := h4 v hv
        have h2 : ¬ H.deg v ≤ 3 := fun h => hlow ⟨v, hv, h⟩
        omega
      obtain ⟨X, hX, hXi, hXc⟩ := exists_indep_sixteen hcon hreg
      refine ⟨X, hX, hXi, fun x hx => hreg x (hX hx), le_trans ?_ hXc⟩
      exact Finset.card_filter_le _ _
  have hdeg : ∑ x ∈ X, H.deg x = 4 * X.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl hXd
  have hE := card_delSet_E hXi
  have hV : (H.delSet X).V.card + X.card = H.V.card := Finset.card_sdiff_add_card_eq_card hXV
  have h1 := (H.delSet X).theorem1
  have h2 := τ_le_delSet hXV
  have h3 := five_m_le h4
  omega

/-- **Theorem D.** Every 5-uniform hypergraph satisfies `288 τ ≤ 51 n + 59 m`. -/
theorem theoremD (H : Hypergraph) : 288 * H.τ ≤ 51 * H.V.card + 59 * H.E.card := by
  induction hs : H.V.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hs
    by_cases h5 : ∃ v ∈ H.V, 5 ≤ H.deg v
    · obtain ⟨v, hv, hd⟩ := h5
      have hV : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have hE := H.card_delV_E v
      have hτ := τ_le_delV hv
      have hIH := ih (H.delV v).V.card (by omega) (H.delV v) rfl
      omega
    · push Not at h5
      have h4 : ∀ v ∈ H.V, H.deg v ≤ 4 := fun v hv => by have := h5 v hv; omega
      have hP := H.isPartition_comps
      have : ∀ C ∈ H.comps,
          288 * (H.restrict C).τ ≤ 51 * C.card + 59 * (H.restrict C).E.card := by
        intro C hC
        refine theoremD_connected _ (connected_restrict hC) fun x hx => ?_
        exact (deg_restrict (comp_closed hC) hx).le.trans (h4 x (comp_subset hC hx))
      have := Finset.sum_le_sum this
      rwa [← Finset.mul_sum, hP.sum_τ, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hP.sum_card_V, hP.sum_card_E] at this

end Hypergraph

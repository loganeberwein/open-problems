import Hypergraph5.Theorems

/-!
# Target 3: Theorem 2, `288 τ ≤ 51 n + 59 m + 1` for connected hypergraphs
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- in a connected hypergraph, `H − v` has at most `4 d(v)` components -/
theorem card_comps_delV_le (hcon : H.Connected) {v : ℕ} (hv : v ∈ H.V) :
    (H.delV v).comps.card ≤ 4 * H.deg v := by
  set N := (H.E.filter (fun e => v ∈ e)).biUnion (fun e => e.erase v) with hN
  have hNc : N.card ≤ 4 * H.deg v := by
    refine Finset.card_biUnion_le.trans ?_
    rw [deg, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
    rw [Finset.card_erase_of_mem hve, H.uniform e he]
  have hsub : (H.delV v).comps ⊆ N.image (H.delV v).compOf := by
    intro C hC
    have hvC : v ∉ C := fun h => Finset.notMem_erase v H.V (comp_subset hC h)
    have : ∃ w ∈ C, w ∈ N := by
      by_contra h
      push Not at h
      have hcl : H.Closed C := by
        intro e he
        by_cases hve : v ∈ e
        · refine Or.inr (Finset.disjoint_left.2 fun w hwe hwC => h w hwC ?_)
          exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hve⟩,
            Finset.mem_erase.2 ⟨fun h => hvC (h ▸ hwC), hwe⟩⟩
        · exact comp_closed hC e (Finset.mem_filter.2 ⟨he, hve⟩)
      have := (connected_iff.1 hcon).2 C ((comp_subset hC).trans (Finset.erase_subset _ _))
        (comp_nonempty hC) hcl
      exact hvC (this.symm ▸ hv)
    obtain ⟨w, hwC, hwN⟩ := this
    exact Finset.mem_image.2 ⟨w, hwN, (comp_eq_compOf hC hwC).symm⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hNc

/-- the closed neighbourhood of `x` -/
def star (H : Hypergraph) (x : ℕ) : Finset ℕ := (H.E.filter (fun e => x ∈ e)).biUnion id

theorem card_star_le (x : ℕ) : (H.star x).card ≤ 1 + 4 * H.deg x := by
  have h1 : H.star x ⊆ insert x ((H.E.filter (fun e => x ∈ e)).biUnion (fun e => e.erase x)) := by
    intro y hy
    obtain ⟨e, he, hye⟩ := Finset.mem_biUnion.1 hy
    rw [Finset.mem_insert]
    by_cases h : y = x
    · exact Or.inl h
    · exact Or.inr (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_erase.2 ⟨h, hye⟩⟩)
  have h2 : ((H.E.filter (fun e => x ∈ e)).biUnion (fun e => e.erase x)).card ≤ 4 * H.deg x := by
    refine Finset.card_biUnion_le.trans ?_
    rw [deg, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
    rw [Finset.card_erase_of_mem hxe, H.uniform e he]
  have h3 := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
  omega

/-- no two members of `X` lie in a common edge -/
def Indep (H : Hypergraph) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ e ∈ H.E, x ∈ e → y ∈ e → x = y

/-- a set of degree-4 vertices, pairwise in no common edge, with `16 |X| ≥ n₄ − 1` -/
theorem exists_indep4 (hcon : H.Connected) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    ∃ X ⊆ H.V.filter (fun v => H.deg v = 4), H.Indep X ∧
      (H.V.filter (fun v => H.deg v = 4)).card ≤ 16 * X.card + 1 := by
  classical
  set D := H.V.filter (fun v => H.deg v = 4) with hD
  let S : Finset ℕ → Finset ℕ := fun X => X.biUnion H.star
  let low : Finset ℕ → Finset ℕ := fun X => (S X).filter (fun v => H.deg v ≤ 3)
  let Good : Finset ℕ → Prop := fun X => H.Indep X ∧ (S X).card ≤ 16 * X.card + 1 + (low X).card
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
    -- it suffices to extend `X` by a vertex `w ∈ B`
    have extend : ∀ w ∈ B,
        (S (insert w X)).card ≤ 16 * (insert w X).card + 1 + (low (insert w X)).card →
        False := by
      intro w hw hc
      obtain ⟨hwD, hwS⟩ := Finset.mem_sdiff.1 hw
      have hwX : w ∉ X := by
        intro h
        have hd : H.deg w = 4 := (Finset.mem_filter.1 hwD).2
        obtain ⟨e, he⟩ : (H.E.filter (fun e => w ∈ e)).Nonempty := by
          rw [← Finset.card_pos]; change 0 < H.deg w; omega
        exact hwS (Finset.mem_biUnion.2 ⟨w, h, Finset.mem_biUnion.2
          ⟨e, he, (Finset.mem_filter.1 he).2⟩⟩)
      have hind : H.Indep (insert w X) := by
        have key : ∀ x ∈ X, ∀ e ∈ H.E, x ∈ e → w ∈ e → False := by
          intro x hx e he hxe hwe
          exact hwS (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2
            ⟨e, Finset.mem_filter.2 ⟨he, hxe⟩, hwe⟩⟩)
        intro x hx y hy e he hxe hye
        rcases Finset.mem_insert.1 hx with h | h <;> rcases Finset.mem_insert.1 hy with h' | h'
        · rw [h, h']
        · exact (key y h' e he hye (h ▸ hxe)).elim
        · exact (key x h e he hxe (h' ▸ hye)).elim
        · exact hXi x h y h' e he hxe hye
      have := hmax (insert w X) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.insert_subset hwD hXD), hind, hc⟩)
      rw [Finset.card_insert_of_notMem hwX] at this
      omega
    have hstar : ∀ w ∈ B, (H.star w).card ≤ 17 := by
      intro w hw
      have hd : H.deg w = 4 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hw).1).2
      have := H.card_star_le w
      omega
    have hSins : ∀ w, S (insert w X) = H.star w ∪ S X := fun w => Finset.biUnion_insert
    rcases X.eq_empty_or_nonempty with hXe | ⟨x, hx⟩
    · obtain ⟨w, hw⟩ := hBne
      refine extend w hw ?_
      have h0 : S X = ∅ := by rw [hXe]; rfl
      have h1 := hstar w hw
      have h2 : (insert w X).card = 1 := by rw [hXe]; rfl
      rw [hSins, h0, Finset.union_empty] at *
      omega
    · have hxS : x ∈ S X := by
        have hd : H.deg x = 4 := (Finset.mem_filter.1 (hXD hx)).2
        obtain ⟨e, he⟩ : (H.E.filter (fun e => x ∈ e)).Nonempty := by
          rw [← Finset.card_pos]; change 0 < H.deg x; omega
        exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2 ⟨e, he, (Finset.mem_filter.1 he).2⟩⟩
      -- `B` is not closed, by connectivity
      have hncl : ¬ H.Closed B := by
        intro hcl
        have hBV : B ⊆ H.V := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
        have := (connected_iff.1 hcon).2 B hBV hBne hcl
        have : x ∈ B := this.symm ▸ hSV X hXD hxS
        exact (Finset.mem_sdiff.1 this).2 hxS
      obtain ⟨e, he, w, z, hwe, hze, hwB, hzB⟩ : ∃ e ∈ H.E, ∃ w z, w ∈ e ∧ z ∈ e ∧ w ∈ B ∧
          z ∉ B := by
        unfold Closed at hncl
        push Not at hncl
        obtain ⟨e, he, h1, h2⟩ := hncl
        obtain ⟨w, hwe, hwB⟩ := Finset.not_disjoint_iff.1 h2
        obtain ⟨z, hze, hzB⟩ := Finset.not_subset.1 h1
        exact ⟨e, he, w, z, hwe, hze, hwB, hzB⟩
      have hzstar : z ∈ H.star w :=
        Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hwe⟩, hze⟩
      refine extend w hwB ?_
      have hwX : w ∉ X := by
        intro h
        exact (Finset.mem_sdiff.1 hwB).2 (Finset.mem_biUnion.2 ⟨w, h, Finset.mem_biUnion.2
          ⟨e, Finset.mem_filter.2 ⟨he, hwe⟩, hwe⟩⟩)
      have hcard := Finset.card_insert_of_notMem hwX
      have h1 := hstar w hwB
      have h2 := Finset.card_union_add_card_inter (H.star w) (S X)
      have hlow : low X ⊆ low (insert w X) :=
        Finset.filter_subset_filter _ (by rw [hSins]; exact Finset.subset_union_right)
      by_cases hzS : z ∈ S X
      · have h3 : 0 < (H.star w ∩ S X).card :=
          Finset.card_pos.2 ⟨z, Finset.mem_inter.2 ⟨hzstar, hzS⟩⟩
        have h4' := Finset.card_le_card hlow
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
        have h4' := Finset.card_le_card (Finset.insert_subset hzlow hlow)
        rw [Finset.card_insert_of_notMem hzlow'] at h4'
        rw [hSins] at *
        omega
  have hdisj : Disjoint D (low X) := by
    refine Finset.disjoint_left.2 fun a ha hb => ?_
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 hb).2
    omega
  have := Finset.card_le_card (Finset.union_subset hcov (Finset.filter_subset _ _ : low X ⊆ S X))
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

/-- delete a set of vertices together with all edges meeting it -/
def delSet (H : Hypergraph) (X : Finset ℕ) : Hypergraph where
  V := H.V \ X
  E := H.E.filter (fun e => Disjoint e X)
  subset e he x hx := by
    obtain ⟨he, hd⟩ := Finset.mem_filter.1 he
    exact Finset.mem_sdiff.2 ⟨H.subset e he hx, Finset.disjoint_left.1 hd hx⟩
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

theorem τ_le_delSet {X : Finset ℕ} (hX : X ⊆ H.V) : H.τ ≤ (H.delSet X).τ + X.card := by
  obtain ⟨T, hT, hc⟩ := (H.delSet X).exists_minT
  have h : H.IsTransversal (T ∪ X) := by
    refine ⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hX, fun e he => ?_⟩
    by_cases hd : Disjoint e X
    · exact (hT.2 e (Finset.mem_filter.2 ⟨he, hd⟩)).mono
        (Finset.inter_subset_inter_left Finset.subset_union_left)
    · obtain ⟨x, hxe, hxX⟩ := Finset.not_disjoint_iff.1 hd
      exact ⟨x, Finset.mem_inter.2 ⟨hxe, Finset.mem_union_right _ hxX⟩⟩
  exact (τ_le h).trans (hc ▸ Finset.card_union_le _ _)

theorem card_delSet_E {X : Finset ℕ} (hX : H.Indep X) :
    (H.delSet X).E.card + ∑ x ∈ X, H.deg x = H.E.card := by
  have hd : (X : Set ℕ).PairwiseDisjoint (fun x => H.E.filter (fun e => x ∈ e)) := by
    intro x hx y hy hne
    refine Finset.disjoint_left.2 fun e h1 h2 => hne ?_
    obtain ⟨he, hxe⟩ := Finset.mem_filter.1 h1
    exact hX x hx y hy e he hxe (Finset.mem_filter.1 h2).2
  have h : ∑ x ∈ X, H.deg x = (H.E.filter (fun e => ¬ Disjoint e X)).card := by
    unfold deg
    rw [← Finset.card_biUnion hd]
    congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨x, hx, he, hxe⟩; exact ⟨he, x, hxe, hx⟩
    · rintro ⟨he, x, hxe, hx⟩; exact ⟨x, hx, he, hxe⟩
  rw [h]
  exact Finset.card_filter_add_card_filter_not _

/-- **Theorem 2.** Every connected 5-uniform hypergraph satisfies `288 τ ≤ 51 n + 59 m + 1`. -/
theorem theorem2 (H : Hypergraph) (hcon : H.Connected) :
    288 * H.τ ≤ 51 * H.V.card + 59 * H.E.card + 1 := by
  induction hs : H.V.card + H.E.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hs
    by_cases h5 : ∃ v ∈ H.V, 5 ≤ H.deg v
    · obtain ⟨v, hv, hd⟩ := h5
      have hP := (H.delV v).isPartition_comps
      have hV : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have hE := H.card_delV_E v
      have hIH : ∀ C ∈ (H.delV v).comps, 288 * ((H.delV v).restrict C).τ
          ≤ 51 * C.card + 59 * ((H.delV v).restrict C).E.card + 1 := by
        intro C hC
        refine ih _ ?_ _ (connected_restrict hC) rfl
        have h1 := Finset.card_le_card (comp_subset hC)
        have h2 : ((H.delV v).restrict C).E.card ≤ (H.delV v).E.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        show C.card + ((H.delV v).restrict C).E.card < H.V.card + H.E.card
        omega
      have hsum := Finset.sum_le_sum hIH
      rw [← Finset.mul_sum, hP.sum_τ, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hP.sum_card_V, hP.sum_card_E, Finset.sum_const,
        smul_eq_mul, mul_one] at hsum
      have hp := card_comps_delV_le hcon hv
      have hτ := τ_le_delV hv
      omega
    · push Not at h5
      have h4 : ∀ v ∈ H.V, H.deg v ≤ 4 := fun v hv => by have := h5 v hv; omega
      obtain ⟨X, hXD, hXi, hXc⟩ := exists_indep4 hcon h4
      have hXV : X ⊆ H.V := hXD.trans (Finset.filter_subset _ _)
      have hdeg : ∑ x ∈ X, H.deg x = 4 * X.card := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 (hXD hx)).2
      have hE := card_delSet_E hXi
      have hV : (H.delSet X).V.card + X.card = H.V.card := Finset.card_sdiff_add_card_eq_card hXV
      have h1 := (H.delSet X).theorem1
      have h2 := τ_le_delSet hXV
      have h3 : 5 * H.E.card ≤ 3 * H.V.card + (H.V.filter (fun v => H.deg v = 4)).card := by
        have : ∑ x ∈ H.V, H.deg x ≤ ∑ x ∈ H.V, (3 + if H.deg x = 4 then 1 else 0) :=
          Finset.sum_le_sum fun x hx => by
            have := h4 x hx
            split_ifs <;> omega
        rw [sum_deg, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole,
          Nat.cast_id, mul_comm H.V.card] at this
        exact this
      omega

end Hypergraph

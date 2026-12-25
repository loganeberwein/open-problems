import Hypergraph5.Theta6Base
import Hypergraph5.Target21

/-!
# `6 τ ≤ n + m` for 6-uniform hypergraphs of maximum degree at most 3

A connected critical hypergraph with `m = 2 τ - 1` has `D = 3n - 6m ≥ 9` (and `≥ 12` unless
`m = 3`), by induction on `m`, splitting at a vertex of degree three.
-/

namespace HypergraphK

open Finset

section Setup

variable {H K : HypergraphK 6} {v : ℕ}

/-- the edges of `H` at a vertex of a component of `K` -/
theorem deg_comp (s : H.Setup v K) {C : Finset ℕ} (hC : C ∈ K.comps) {x : ℕ} (hx : x ∈ C) :
    (K.restrict C).deg x + ((H.E \ K.E).filter (fun h => x ∈ h)).card = H.deg x := by
  classical
  have h1 : (K.restrict C).E.filter (fun e => x ∈ e) = K.E.filter (fun e => x ∈ e) := by
    ext e
    simp only [mem_filter, mem_restrict_E]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (comp_closed hC).sub_of_mem h.1 h.2 hx⟩, h.2⟩⟩
  have h2 : H.E.filter (fun e => x ∈ e)
      = K.E.filter (fun e => x ∈ e) ∪ (H.E \ K.E).filter (fun e => x ∈ e) := by
    rw [← filter_union, union_sdiff_of_subset s.E_sub_H]
  unfold deg
  rw [h1, h2, card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)]

theorem comp_sub_V (s : H.Setup v K) {C : Finset ℕ} (hC : C ∈ K.comps) : C ⊆ H.V := by
  have h : C ⊆ K.V := comp_subset hC
  rw [s.V_eq] at h
  exact h.trans (erase_subset _ _)

theorem comp_deg_le (s : H.Setup v K) (hΔ : ∀ x ∈ H.V, H.deg x ≤ 3) {C : Finset ℕ}
    (hC : C ∈ K.comps) : ∀ x ∈ (K.restrict C).V, (K.restrict C).deg x ≤ 3 := by
  intro x hx
  have h := deg_comp s hC hx
  have := hΔ x (comp_sub_V s hC hx)
  omega

/-- the traces on a set of vertices, counted by vertex -/
theorem sum_inter_card (N : Finset (Finset ℕ)) (C : Finset ℕ) :
    ∑ h ∈ N, (h ∩ C).card = ∑ x ∈ C, (N.filter (fun h => x ∈ h)).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_comm]

/-- the total trace at a component is at most its defect -/
theorem sum_trace_le (s : H.Setup v K) (hΔ : ∀ x ∈ H.V, H.deg x ≤ 3) {C : Finset ℕ}
    (hC : C ∈ K.comps) : (∑ h ∈ H.E \ K.E, (h ∩ C).card : ℤ) ≤ (K.restrict C).defect := by
  rw [defect_eq_sum]
  have h := sum_inter_card (H.E \ K.E) C
  have h' : (∑ h ∈ H.E \ K.E, ((h ∩ C).card : ℤ))
      = ∑ x ∈ C, (((H.E \ K.E).filter (fun h => x ∈ h)).card : ℤ) := by exact_mod_cast h
  rw [h']
  refine sum_le_sum fun x hx => ?_
  have h1 := deg_comp s hC hx
  have h2 := hΔ x (comp_sub_V s hC hx)
  omega

/-- the total size of the constraints -/
theorem sum_constraints (s : H.Setup v K) (hv : v ∈ H.V) :
    (∑ h ∈ H.E \ K.E, (h ∩ K.V).card) + H.deg v = 6 * (H.E \ K.E).card := by
  classical
  have h1 : ∀ h ∈ H.E \ K.E, (h ∩ K.V).card + (if v ∈ h then 1 else 0) = 6 := by
    intro h hh
    have hhH := (mem_sdiff.1 hh).1
    have hsub := H.subset h hhH
    have h2 : h ∩ K.V = h.erase v := by
      rw [s.V_eq]
      ext x
      simp only [mem_inter, mem_erase]
      exact ⟨fun a => ⟨a.2.1, a.1⟩, fun a => ⟨a.2, a.1, hsub a.2⟩⟩
    have h3 := H.uniform h hhH
    rw [h2]
    split
    · rename_i hvh
      rw [card_erase_add_one hvh, h3]
    · rename_i hvh
      rw [erase_eq_of_notMem hvh, h3, add_zero]
  have h4 : ∑ h ∈ H.E \ K.E, (if v ∈ h then 1 else 0) = H.deg v := by
    rw [← card_filter]
    unfold deg
    congr 1
    ext e
    simp only [mem_filter, mem_sdiff]
    refine ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, fun hK => ?_⟩, a.2⟩⟩
    exact (mem_filter.1 (s.E_sub hK)).2 a.2
  rw [← h4, ← sum_add_distrib, sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]

/-- a system of representatives for the components other than `C` keeps `f` and `g` apart -/
def Sep (H K : HypergraphK 6) (C f g : Finset ℕ) : Prop :=
  ∀ Q, (K.restrict C).MinT Q → (f ∩ Q).Nonempty → (g ∩ Q).Nonempty → False

variable [DecidablePred K.Big]

/-- tight sets of components that share a constraint have a tight union -/
theorem tight_union (s : H.Setup v K) (hcon : H.Connected) (hc : H.Critical)
    {U W : Finset (Finset ℕ)} (hU : U ⊆ K.comps.filter K.Big) (hW : W ⊆ K.comps.filter K.Big)
    (tU : (H.touching K U).card = U.card + 1) (tW : (H.touching K W).card = W.card + 1)
    {f : Finset ℕ} (fU : f ∈ H.touching K U) (fW : f ∈ H.touching K W) :
    (H.touching K (U ∪ W)).card = (U ∪ W).card + 1 := by
  classical
  have hB : ∀ X : Finset (Finset ℕ), X ⊆ K.comps.filter K.Big → X.Nonempty →
      X.card + 1 ≤ (H.touching K X).card := fun X hX hne =>
    lemmaB s hcon hc (hX.trans (filter_subset _ _)) (fun C hC => (mem_filter.1 (hX hC)).2) hne
  have hUn : (U ∪ W).Nonempty := by
    obtain ⟨_, C, hC, _⟩ := mem_filter.1 fU
    exact ⟨C, mem_union_left _ hC⟩
  have h1 : H.touching K (U ∪ W) = H.touching K U ∪ H.touching K W := by
    ext h
    simp only [touching, mem_filter, mem_union]
    constructor
    · rintro ⟨hh, C, hC | hC, hne⟩
      · exact Or.inl ⟨hh, C, hC, hne⟩
      · exact Or.inr ⟨hh, C, hC, hne⟩
    · rintro (⟨hh, C, hC, hne⟩ | ⟨hh, C, hC, hne⟩)
      · exact ⟨hh, C, Or.inl hC, hne⟩
      · exact ⟨hh, C, Or.inr hC, hne⟩
  have h2 : H.touching K (U ∩ W) ⊆ H.touching K U ∩ H.touching K W := by
    intro h hh
    simp only [touching, mem_filter, mem_inter] at hh ⊢
    obtain ⟨hh, C, ⟨a, b⟩, hne⟩ := hh
    exact ⟨⟨hh, C, a, hne⟩, hh, C, b, hne⟩
  have h3 : (U ∩ W).card + 1 ≤ (H.touching K U ∩ H.touching K W).card := by
    rcases (U ∩ W).eq_empty_or_nonempty with h | h
    · rw [h, card_empty]
      exact card_pos.2 ⟨f, mem_inter.2 ⟨fU, fW⟩⟩
    · exact (hB _ (inter_subset_left.trans hU) h).trans (card_le_card h2)
  have h4 := card_union_add_card_inter (H.touching K U) (H.touching K W)
  have h5 := card_union_add_card_inter U W
  have h6 := hB _ (union_subset hU hW) hUn
  rw [h1] at h6 ⊢
  omega

/-- two constraints are separated at `C` unless a tight set of other components touches both -/
theorem sep_of_no_tight (s : H.Setup v K) (hcon : H.Connected) (hc : H.Critical)
    (hN : (H.E \ K.E).card = (K.comps.filter K.Big).card + 1) {C f g : Finset ℕ}
    (hC : C ∈ K.comps.filter K.Big) (hf : f ∈ H.E \ K.E) (hg : g ∈ H.E \ K.E) (hfg : f ≠ g)
    (h : ∀ U ⊆ (K.comps.filter K.Big).erase C, (H.touching K U).card = U.card + 1 →
      f ∈ H.touching K U → g ∈ H.touching K U → False) : Sep H K C f g := by
  classical
  set B := K.comps.filter K.Big with hBdef
  set T : (↥(B.erase C)) → Finset (Finset ℕ) :=
    fun D => ((H.touching K {D.1}).erase f).erase g with hT
  have hall : ∀ A : Finset (↥(B.erase C)), A.card ≤ (A.biUnion T).card := by
    intro A
    set U := A.image Subtype.val with hUdef
    have hUc : U.card = A.card := card_image_of_injective _ Subtype.val_injective
    rcases U.eq_empty_or_nonempty with h0 | hne
    · rw [h0, card_empty] at hUc
      omega
    have hUsub : U ⊆ B.erase C := by
      intro D hD
      obtain ⟨a, _, rfl⟩ := mem_image.1 hD
      exact a.2
    have hUB : U ⊆ B := hUsub.trans (erase_subset _ _)
    have h1 : ((H.touching K U).erase f).erase g ⊆ A.biUnion T := by
      intro e he
      obtain ⟨heg, he⟩ := mem_erase.1 he
      obtain ⟨hef, he⟩ := mem_erase.1 he
      obtain ⟨heN, D, hD, hne⟩ := mem_filter.1 he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hD
      refine mem_biUnion.2 ⟨a, ha, mem_erase.2 ⟨heg, mem_erase.2 ⟨hef, mem_filter.2 ⟨heN, ?_⟩⟩⟩⟩
      exact ⟨a.1, mem_singleton_self _, hne⟩
    have h2 := lemmaB s hcon hc (hUB.trans (filter_subset _ _))
      (fun D hD => (mem_filter.1 (hUB hD)).2) hne
    have h3 := card_le_card h1
    by_cases hfg' : f ∈ H.touching K U ∧ g ∈ H.touching K U
    · have h4 : (H.touching K U).card ≠ U.card + 1 := fun ht => h U hUsub ht hfg'.1 hfg'.2
      have h5 := pred_card_le_card_erase (s := H.touching K U) (a := f)
      have h6 := pred_card_le_card_erase (s := (H.touching K U).erase f) (a := g)
      omega
    · rcases not_and_or.1 hfg' with h4 | h4
      · rw [erase_eq_of_notMem h4] at h3
        have h6 := pred_card_le_card_erase (s := H.touching K U) (a := g)
        omega
      · rw [erase_right_comm, erase_eq_of_notMem h4] at h3
        have h6 := pred_card_le_card_erase (s := H.touching K U) (a := f)
        omega
  obtain ⟨τ', hinj, hτ⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 hall
  -- `τ'` matches the other components onto the other constraints
  have himg : univ.image τ' = ((H.E \ K.E).erase f).erase g := by
    refine eq_of_subset_of_card_le (fun e he => ?_) ?_
    · obtain ⟨D, _, rfl⟩ := mem_image.1 he
      obtain ⟨hg', h'⟩ := mem_erase.1 (hτ D)
      obtain ⟨hf', h'⟩ := mem_erase.1 h'
      exact mem_erase.2 ⟨hg', mem_erase.2 ⟨hf', (mem_filter.1 h').1⟩⟩
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe,
        card_erase_of_mem (mem_erase.2 ⟨hfg.symm, hg⟩), card_erase_of_mem hf,
        card_erase_of_mem hC, hN]
      omega
  intro Q hQ hfQ hgQ
  refine forced_apart s (mem_filter.1 hC).1 (f := f) (g := g)
    (fun D => if hD : D ∈ B.erase C then τ' ⟨D, hD⟩ else ∅) (fun e he hef heg => ?_) hQ hfQ hgQ
  have : e ∈ univ.image τ' := by
    rw [himg]
    exact mem_erase.2 ⟨heg, mem_erase.2 ⟨hef, he⟩⟩
  obtain ⟨D, _, hD⟩ := mem_image.1 this
  obtain ⟨hDC, hDB⟩ := mem_erase.1 D.2
  refine ⟨D.1, hDB, hDC, ?_, ?_⟩
  · simp only [dif_pos D.2]
    exact hD
  · have h' := (mem_erase.1 (mem_erase.1 (hτ D)).2).2
    obtain ⟨_, D', hD', hne⟩ := mem_filter.1 h'
    rw [mem_singleton.1 hD', hD] at hne
    exact hne

/-- **Lemma 4 (b).** A component has two constraints separated at it, and every constraint
touching it is separated from one of the two. -/
theorem two_classes (s : H.Setup v K) (hcon : H.Connected) (hc : H.Critical)
    (hN : (H.E \ K.E).card = (K.comps.filter K.Big).card + 1) {C : Finset ℕ}
    (hC : C ∈ K.comps.filter K.Big) :
    ∃ f ∈ H.touching K {C}, ∃ g ∈ H.touching K {C}, Sep H K C f g ∧
      ∀ h ∈ H.touching K {C}, h ≠ f → h ≠ g → Sep H K C h f ∨ Sep H K C h g := by
  classical
  set B := K.comps.filter K.Big with hBdef
  set NS : Finset ℕ → Finset ℕ → Prop := fun f g => ∃ U ⊆ B.erase C,
    (H.touching K U).card = U.card + 1 ∧ f ∈ H.touching K U ∧ g ∈ H.touching K U with hNS
  have hsep : ∀ f ∈ H.touching K {C}, ∀ g ∈ H.touching K {C}, f ≠ g → ¬ NS f g →
      Sep H K C f g := fun f hf g hg hfg hn =>
    sep_of_no_tight s hcon hc hN hC (mem_filter.1 hf).1 (mem_filter.1 hg).1 hfg
      fun U hU ht hfU hgU => hn ⟨U, hU, ht, hfU, hgU⟩
  have htwo : 2 ≤ (H.touching K {C}).card := by
    have := lemmaB s hcon hc (U := {C}) (singleton_subset_iff.2 (mem_filter.1 hC).1)
      (fun D hD => by rw [mem_singleton.1 hD]; exact (mem_filter.1 hC).2) (singleton_nonempty C)
    simpa using this
  have hex : ∃ f ∈ H.touching K {C}, ∃ g ∈ H.touching K {C}, f ≠ g ∧ ¬ NS f g := by
    by_contra hcontra
    push Not at hcontra
    obtain ⟨f0, hf0⟩ := card_pos.1 (by omega : 0 < (H.touching K {C}).card)
    have hgrow : ∀ S ⊆ H.touching K {C}, ∀ g0 ∈ H.touching K {C}, g0 ≠ f0 →
        ∃ U ⊆ B.erase C, (H.touching K U).card = U.card + 1 ∧ f0 ∈ H.touching K U ∧
          g0 ∈ H.touching K U ∧ S ⊆ H.touching K U := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _ g0 hg0 hne
        obtain ⟨U, hU, ht, h1, h2⟩ := hcontra f0 hf0 g0 hg0 hne.symm
        exact ⟨U, hU, ht, h1, h2, empty_subset _⟩
      | insert a S ha ih =>
        intro hS g0 hg0 hne
        obtain ⟨U, hU, ht, h1, h2, h3⟩ := ih ((subset_insert _ _).trans hS) g0 hg0 hne
        by_cases haf : a = f0
        · exact ⟨U, hU, ht, h1, h2, insert_subset (haf ▸ h1) h3⟩
        obtain ⟨W, hW, tW, w1, w2⟩ := hcontra f0 hf0 a (hS (mem_insert_self _ _)) (Ne.symm haf)
        have hmono : ∀ X Y : Finset (Finset ℕ), X ⊆ Y → H.touching K X ⊆ H.touching K Y := by
          intro X Y hXY e he
          obtain ⟨heN, D, hD, hne'⟩ := mem_filter.1 he
          exact mem_filter.2 ⟨heN, D, hXY hD, hne'⟩
        have hUW := tight_union s hcon hc (hU.trans (erase_subset _ _))
          (hW.trans (erase_subset _ _)) ht tW h1 w1
        refine ⟨U ∪ W, union_subset hU hW, hUW, hmono _ _ subset_union_left h1,
          hmono _ _ subset_union_left h2, insert_subset (hmono _ _ subset_union_right w2)
          (h3.trans (hmono _ _ subset_union_left))⟩
    obtain ⟨g0, hg0, hne⟩ := exists_mem_ne (by omega : 1 < (H.touching K {C}).card) f0
    obtain ⟨U, hU, ht, _, _, hsub⟩ := hgrow _ (Subset.refl _) g0 hg0 hne
    have hCU : C ∉ U := fun h => (mem_erase.1 (hU h)).1 rfl
    have hUC : H.touching K (insert C U) = H.touching K U := by
      refine Subset.antisymm (fun e he => ?_) (fun e he => ?_)
      · obtain ⟨heN, D, hD, hne'⟩ := mem_filter.1 he
        rcases mem_insert.1 hD with rfl | hD
        · exact hsub (mem_filter.2 ⟨heN, D, mem_singleton_self _, hne'⟩)
        · exact mem_filter.2 ⟨heN, D, hD, hne'⟩
      · obtain ⟨heN, D, hD, hne'⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨heN, D, mem_insert_of_mem hD, hne'⟩
    have hsubB : insert C U ⊆ B := insert_subset hC (hU.trans (erase_subset _ _))
    have := lemmaB s hcon hc (hsubB.trans (filter_subset _ _))
      (fun D hD => (mem_filter.1 (hsubB hD)).2) (insert_nonempty C U)
    rw [hUC, card_insert_of_notMem hCU] at this
    omega
  obtain ⟨f, hf, g, hg, hfg, hn⟩ := hex
  refine ⟨f, hf, g, hg, hsep f hf g hg hfg hn, fun h hh hhf hhg => ?_⟩
  by_cases h1 : NS h f
  · by_cases h2 : NS h g
    · obtain ⟨U, hU, tU, uh, uf⟩ := h1
      obtain ⟨W, hW, tW, wh, wg⟩ := h2
      have hmono : ∀ X Y : Finset (Finset ℕ), X ⊆ Y → H.touching K X ⊆ H.touching K Y := by
        intro X Y hXY e he
        obtain ⟨heN, D, hD, hne'⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨heN, D, hXY hD, hne'⟩
      have hUW := tight_union s hcon hc (hU.trans (erase_subset _ _))
        (hW.trans (erase_subset _ _)) tU tW uh wh
      exact absurd ⟨U ∪ W, union_subset hU hW, hUW, hmono _ _ subset_union_left uf,
        hmono _ _ subset_union_right wg⟩ hn
    · exact Or.inr (hsep h hh g hg hhg h2)
  · exact Or.inl (hsep h hh f hf hhf h1)

/-- at a three-edge component with `D = 9` the total trace is at most 3 -/
theorem small_trace (s : H.Setup v K) (hcon : H.Connected) (hc : H.Critical)
    (hΔ : ∀ x ∈ H.V, H.deg x ≤ 3)
    (hN : (H.E \ K.E).card = (K.comps.filter K.Big).card + 1) {C : Finset ℕ}
    (hC : C ∈ K.comps.filter K.Big) (hm : (K.restrict C).E.card = 3)
    (hτ : (K.restrict C).τ = 2) (hD : (K.restrict C).defect = 9) :
    ∑ h ∈ H.E \ K.E, (h ∩ C).card ≤ 3 := by
  classical
  have hCc := (mem_filter.1 hC).1
  have hV : C.card = 9 := by
    have h := hD
    unfold defect at h
    rw [hm] at h
    simp only [restrict_V] at h
    omega
  -- no vertex lies in all three edges, so every vertex lies in exactly two
  have hle2 : ∀ x ∈ C, (K.restrict C).deg x ≤ 2 := by
    intro x hx
    by_contra h
    have hall : (K.restrict C).E.filter (fun e => x ∈ e) = (K.restrict C).E :=
      eq_of_subset_of_card_le (filter_subset _ _) (by unfold deg at h; omega)
    have := τ_le_one_of_common (H := K.restrict C) hx fun e he => by
      rw [← hall] at he; exact (mem_filter.1 he).2
    omega
  have hdeg : ∀ x ∈ C, (K.restrict C).deg x = 2 := by
    have hsum : ∑ x ∈ C, (K.restrict C).deg x = 18 := by
      have h := sum_deg_eq_mul (K.restrict C)
      rw [hm] at h
      exact h
    have := (sum_eq_sum_iff_of_le hle2).1 (by rw [hsum, sum_const, hV]; rfl)
    exact this
  obtain ⟨f, hf, g, hg, hfg, hrest⟩ := two_classes s hcon hc hN hC
  have hne : ∀ h ∈ H.touching K {C}, (h ∩ C).Nonempty := by
    intro h hh
    obtain ⟨_, D, hD', hne'⟩ := mem_filter.1 hh
    rwa [mem_singleton.1 hD'] at hne'
  obtain ⟨x, hx⟩ := hne f hf
  obtain ⟨hxf, hxC⟩ := mem_inter.1 hx
  -- the two edges `E1`, `E2` at `x` and the third edge `E3`
  obtain ⟨E1, E2, h12, hxE⟩ := card_eq_two.1 (hdeg x hxC)
  have hE1 : E1 ∈ (K.restrict C).E ∧ x ∈ E1 := mem_filter.1 (hxE ▸ mem_insert_self _ _)
  have hE2 : E2 ∈ (K.restrict C).E ∧ x ∈ E2 :=
    mem_filter.1 (hxE ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨E3, hE3⟩ : ∃ E3, ((K.restrict C).E.erase E1).erase E2 = {E3} := by
    refine card_eq_one.1 ?_
    rw [card_erase_of_mem (mem_erase.2 ⟨h12.symm, hE2.1⟩), card_erase_of_mem hE1.1, hm]
  have hE3m : E3 ∈ ((K.restrict C).E.erase E1).erase E2 := hE3 ▸ mem_singleton_self _
  obtain ⟨h32, hE3m⟩ := mem_erase.1 hE3m
  obtain ⟨h31, hE3E⟩ := mem_erase.1 hE3m
  have hxE3 : x ∉ E3 := by
    intro h
    have : E3 ∈ (K.restrict C).E.filter (fun e => x ∈ e) := mem_filter.2 ⟨hE3E, h⟩
    rw [hxE, mem_insert, mem_singleton] at this
    exact this.elim h31 h32
  have hthree : ∀ e ∈ (K.restrict C).E, e = E1 ∨ e = E2 ∨ e = E3 := by
    intro e he
    by_cases a : e = E1
    · exact Or.inl a
    by_cases b : e = E2
    · exact Or.inr (Or.inl b)
    have : e ∈ ((K.restrict C).E.erase E1).erase E2 :=
      mem_erase.2 ⟨b, mem_erase.2 ⟨a, he⟩⟩
    rw [hE3, mem_singleton] at this
    exact Or.inr (Or.inr this)
  -- a vertex of `E1 ∩ E2` and a vertex of `E3` form a minimum transversal
  have htrans : ∀ a b : ℕ, a ∈ C → b ∈ C → a ∈ E1 → a ∈ E2 → b ∈ E3 →
      (K.restrict C).MinT {a, b} := by
    intro a b ha hb ha1 ha2 hb3
    have ht : (K.restrict C).IsTransversal {a, b} := by
      refine ⟨insert_subset ha (singleton_subset_iff.2 hb), fun e he => ?_⟩
      rcases hthree e he with rfl | rfl | rfl
      · exact ⟨a, mem_inter.2 ⟨ha1, mem_insert_self _ _⟩⟩
      · exact ⟨a, mem_inter.2 ⟨ha2, mem_insert_self _ _⟩⟩
      · exact ⟨b, mem_inter.2 ⟨hb3, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    refine ⟨ht, le_antisymm ?_ (τ_le ht)⟩
    rw [hτ]
    exact card_le_two
  have hin : ∀ y ∈ C, y ∉ E3 → y ∈ E1 ∧ y ∈ E2 := by
    intro y hy h3
    have hsub : (K.restrict C).E.filter (fun e => y ∈ e) ⊆ {E1, E2} := by
      intro e he
      obtain ⟨he, hye⟩ := mem_filter.1 he
      rcases hthree e he with rfl | rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact absurd hye h3
    have heq := eq_of_subset_of_card_le hsub (card_le_two.trans (hdeg y hy).ge)
    have a1 : E1 ∈ (K.restrict C).E.filter (fun e => y ∈ e) := heq ▸ mem_insert_self _ _
    have a2 : E2 ∈ (K.restrict C).E.filter (fun e => y ∈ e) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ⟨(mem_filter.1 a1).2, (mem_filter.1 a2).2⟩
  -- a constraint separated from one with a vertex in `E1 ∩ E2` avoids `E3`
  have hav : ∀ p q : Finset ℕ, Sep H K C p q →
      (∃ a ∈ p, a ∈ C ∧ a ∈ E1 ∧ a ∈ E2) → ∀ y ∈ q, y ∈ C → y ∈ E1 ∧ y ∈ E2 := by
    rintro p q hpq ⟨a, hap, haC, ha1, ha2⟩ y hyq hyC
    refine hin y hyC fun hy3 => ?_
    exact hpq _ (htrans a y haC hyC ha1 ha2 hy3)
      ⟨a, mem_inter.2 ⟨hap, mem_insert_self _ _⟩⟩
      ⟨y, mem_inter.2 ⟨hyq, mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have hg_in := hav f g hfg ⟨x, hxf, hxC, hE1.2, hE2.2⟩
  obtain ⟨y, hy⟩ := hne g hg
  obtain ⟨hyg, hyC⟩ := mem_inter.1 hy
  obtain ⟨hy1, hy2⟩ := hg_in y hyg hyC
  have hgf : Sep H K C g f := fun Q hQ a b => hfg Q hQ b a
  have hf_in := hav g f hgf ⟨y, hyg, hyC, hy1, hy2⟩
  have hall : ∀ h ∈ H.E \ K.E, h ∩ C ⊆ E1 ∩ E2 := by
    intro h hh z hz
    obtain ⟨hzh, hzC⟩ := mem_inter.1 hz
    refine mem_inter.2 ?_
    have hht : h ∈ H.touching K {C} :=
      mem_filter.2 ⟨hh, C, mem_singleton_self _, ⟨z, hz⟩⟩
    by_cases hhf : h = f
    · exact hf_in z (hhf ▸ hzh) hzC
    by_cases hhg : h = g
    · exact hg_in z (hhg ▸ hzh) hzC
    rcases hrest h hht hhf hhg with hs | hs
    · exact hav f h (fun Q hQ a b => hs Q hQ b a) ⟨x, hxf, hxC, hE1.2, hE2.2⟩ z hzh hzC
    · exact hav g h (fun Q hQ a b => hs Q hQ b a) ⟨y, hyg, hyC, hy1, hy2⟩ z hzh hzC
  -- `E1 ∩ E2` has at most 3 vertices and each lies in at most one constraint
  have hI : (E1 ∩ E2).card ≤ 3 := by
    have hsub1 : E1 ∩ E2 ⊆ C \ E3 := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_inter.1 hz
      have hzC : z ∈ C := (mem_restrict_E.1 hE1.1).2 z1
      refine mem_sdiff.2 ⟨hzC, fun z3 => ?_⟩
      have : (K.restrict C).E ⊆ (K.restrict C).E.filter (fun e => z ∈ e) := by
        intro e he
        refine mem_filter.2 ⟨he, ?_⟩
        rcases hthree e he with rfl | rfl | rfl
        exacts [z1, z2, z3]
      have h1 := card_le_card this
      have h2 := hdeg z hzC
      unfold deg at h2
      omega
    have h3 := card_le_card hsub1
    rw [card_sdiff_of_subset (mem_restrict_E.1 hE3E).2, hV, (K.restrict C).uniform E3 hE3E] at h3
    exact h3
  have heq : ∀ h ∈ H.E \ K.E, (h ∩ C).card = (h ∩ (E1 ∩ E2)).card := by
    intro h hh
    congr 1
    refine Subset.antisymm (fun z hz => mem_inter.2 ⟨(mem_inter.1 hz).1, hall h hh hz⟩)
      (fun z hz => mem_inter.2 ⟨(mem_inter.1 hz).1, ?_⟩)
    exact (mem_restrict_E.1 hE1.1).2 (mem_inter.1 (mem_inter.1 hz).2).1
  rw [sum_congr rfl heq, sum_inter_card]
  refine le_trans (sum_le_sum (g := fun _ => 1) fun z hz => ?_) (by simpa using hI)
  have hzC : z ∈ C := (mem_restrict_E.1 hE1.1).2 (mem_inter.1 hz).1
  have h1 := deg_comp s hCc hzC
  have h2 := hΔ z (comp_sub_V s hCc hzC)
  have h3 := hdeg z hzC
  omega

end Setup

/-- the induction hypothesis: the defect bound for hypergraphs with fewer than `m` edges -/
def Below (m : ℕ) : Prop :=
  ∀ H : HypergraphK 6, H.E.card < m → H.Connected → H.Critical → (∀ v ∈ H.V, H.deg v ≤ 3) →
    H.E.card + 1 = 2 * H.τ → (if H.E.card = 3 then 9 else 12) ≤ H.defect

/-- **Type I.** At a vertex of degree three there is an edge `F` whose vertices have degree at
most 2, such that every other edge meeting `F` contains `v`, one of them in three vertices. -/
theorem typeI {H : HypergraphK 6} (hcon : H.Connected) (hc : H.Critical)
    (hΔ : ∀ x ∈ H.V, H.deg x ≤ 3) (hm : H.E.card + 1 = 2 * H.τ) (h5 : 5 ≤ H.E.card)
    (hD : H.defect ≤ 9) (ih : Below H.E.card) {v : ℕ} (hv : v ∈ H.V) (hd : H.deg v = 3) :
    ∃ F ∈ H.E, (∀ x ∈ F, H.deg x ≤ 2) ∧ (∀ e ∈ H.E, e ≠ F → (e ∩ F).Nonempty → v ∈ e) ∧
      ∃ e ∈ H.E, v ∈ e ∧ 3 ≤ (e ∩ F).card := by
  classical
  obtain ⟨e0, he0⟩ := card_pos.1 (show 0 < (H.E.filter (fun e => v ∈ e)).card by
    unfold deg at hd; omega)
  obtain ⟨he0, hve0⟩ := mem_filter.1 he0
  obtain ⟨_, K, s⟩ := exists_setup hc he0 hve0
  obtain ⟨hN, hcomp⟩ := split hcon hc hm s ⟨e0, he0, hve0⟩
  set B := K.comps.filter K.Big with hBdef
  have hsum := sum_constraints s hv
  rw [hd] at hsum
  -- the edges of the components
  have hE : ∑ C ∈ B, (K.restrict C).E.card = K.E.card := K.sum_big_E
  have hNE : (H.E \ K.E).card + K.E.card = H.E.card := card_sdiff_add_card_eq_card s.E_sub_H
  have hN3 : 3 ≤ (H.E \ K.E).card := by
    rw [← hd]
    refine card_le_card fun e he => ?_
    obtain ⟨he, hve⟩ := mem_filter.1 he
    exact mem_sdiff.2 ⟨he, fun hK => (mem_filter.1 (s.E_sub hK)).2 hve⟩
  have hlt : ∀ C ∈ B, (K.restrict C).E.card + 4 ≤ H.E.card := by
    intro C hC
    have h1 := add_sum_erase B (fun C => (K.restrict C).E.card) hC
    have h2 : ∑ D ∈ B.erase C, 1 ≤ ∑ D ∈ B.erase C, (K.restrict D).E.card :=
      sum_le_sum fun D hD => card_pos.2 (mem_filter.1 (mem_of_mem_erase hD)).2
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hC] at h2
    omega
  have hIH : ∀ C ∈ B, (if (K.restrict C).E.card = 3 then 9 else 12) ≤ (K.restrict C).defect := by
    intro C hC
    have hC' := (mem_filter.1 hC).1
    have := hlt C hC
    exact ih _ (by omega) (connected_restrict hC') (critical_restrict s.crit hC')
      (comp_deg_le s hΔ hC') (hcomp C hC)
  -- the total trace, split between the components with and without edges
  set S := K.comps.filter (fun C => ¬ K.Big C) with hSdef
  have htot : ∑ h ∈ H.E \ K.E, (h ∩ K.V).card
      = ∑ C ∈ K.comps, ∑ h ∈ H.E \ K.E, (h ∩ C).card := by
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    have hP := K.isPartition_comps
    have : h ∩ K.V = K.comps.biUnion (fun C => h ∩ C) := by
      conv_lhs => rw [← hP.cover]
      rw [inter_biUnion]
      rfl
    rw [this, card_biUnion]
    intro C hC D hD' hne
    exact (hP.disj hC hD' hne).mono inter_subset_right inter_subset_right
  have htot' : (∑ C ∈ B, (∑ h ∈ H.E \ K.E, ((h ∩ C).card : ℤ)))
      + (∑ C ∈ S, (∑ h ∈ H.E \ K.E, ((h ∩ C).card : ℤ))) + 3 = 6 * ((H.E \ K.E).card : ℤ) := by
    rw [sum_filter_add_sum_filter_not]
    rw [htot] at hsum
    exact_mod_cast hsum
  have hdef : (∑ C ∈ B, (K.restrict C).defect) + (∑ C ∈ S, (K.restrict C).defect)
      = H.defect - 3 + 6 * ((H.E \ K.E).card : ℤ) := by
    rw [sum_filter_add_sum_filter_not, sum_defect, defect_setup s hv]
    norm_num
  have hSdefect : ∀ C ∈ S, (K.restrict C).defect = 3 * (C.card : ℤ) := by
    intro C hC
    have h0 : (K.restrict C).E = ∅ := not_nonempty_iff_eq_empty.1 (mem_filter.1 hC).2
    simp [defect, h0]
  have hSsum : ∑ C ∈ S, (K.restrict C).defect = 3 * ∑ C ∈ S, (C.card : ℤ) := by
    rw [mul_sum]
    exact sum_congr rfl hSdefect
  have hStr : ∑ C ∈ S, (∑ h ∈ H.E \ K.E, ((h ∩ C).card : ℤ)) ≤ ∑ C ∈ S, (K.restrict C).defect :=
    sum_le_sum fun C hC => sum_trace_le s hΔ (mem_filter.1 hC).1
  have hBtr : ∀ C ∈ B, (∑ h ∈ H.E \ K.E, ((h ∩ C).card : ℤ))
      ≤ 3 * (K.restrict C).defect - 24 := by
    intro C hC
    have h1 := hIH C hC
    have h2 := sum_trace_le s hΔ (mem_filter.1 hC).1
    have hdvd : (3 : ℤ) ∣ (K.restrict C).defect := by
      unfold defect
      omega
    by_cases h9 : (K.restrict C).defect = 9
    · have h3 : (K.restrict C).E.card = 3 := by
        by_contra h
        rw [if_neg h] at h1
        omega
      have hτ : (K.restrict C).τ = 2 := by
        have := hcomp C hC
        omega
      have h4 := small_trace s hcon hc hΔ hN hC h3 hτ h9
      have h5' : (∑ h ∈ H.E \ K.E, ((h ∩ C).card : ℤ)) ≤ 3 := by exact_mod_cast h4
      omega
    · have h12 : 12 ≤ (K.restrict C).defect := by
        split at h1 <;> omega
      omega
  have hBtr' := sum_le_sum hBtr
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hBtr'
  have hBd : (9 : ℤ) * B.card ≤ ∑ C ∈ B, (K.restrict C).defect := by
    have : ∀ C ∈ B, (9 : ℤ) ≤ (K.restrict C).defect := by
      intro C hC
      have := hIH C hC
      split at this <;> omega
    have h := sum_le_sum this
    rwa [sum_const, nsmul_eq_mul, mul_comm] at h
  have hScard : (0 : ℤ) ≤ ∑ C ∈ S, (C.card : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hNZ : ((H.E \ K.E).card : ℤ) = B.card + 1 := by exact_mod_cast hN
  have hN3Z : (3 : ℤ) ≤ (H.E \ K.E).card := by exact_mod_cast hN3
  -- so there is no extra constraint, two components and at most one isolated vertex
  have hBc : B.card = 2 := by omega
  have hS1 : ∑ C ∈ S, (C.card : ℤ) ≤ 1 := by omega
  have hNc : (H.E \ K.E).card = 3 := by omega
  set N := H.E \ K.E with hNdef
  have hNv : ∀ h ∈ N, v ∈ h := by
    have : H.E.filter (fun e => v ∈ e) = N := by
      refine eq_of_subset_of_card_le (fun e he => ?_) (by unfold deg at hd; omega)
      obtain ⟨he, hve⟩ := mem_filter.1 he
      exact mem_sdiff.2 ⟨he, fun hK => (mem_filter.1 (s.E_sub hK)).2 hve⟩
    intro h hh
    rw [← this] at hh
    exact (mem_filter.1 hh).2
  -- the vertices of `K` outside the two components
  set W := S.biUnion id with hWdef
  have hWc : W.card ≤ 1 := by
    have h1 : W.card ≤ ∑ C ∈ S, C.card := card_biUnion_le
    have h2 : ∑ C ∈ S, C.card ≤ 1 := by exact_mod_cast hS1
    omega
  -- the key facts, symmetric in the two components
  have hkey : ∀ C C' : Finset ℕ, B = {C, C'} → C ≠ C' →
      (∀ h ∈ N, 5 ≤ (h ∩ C).card + (h ∩ C').card + W.card) ∧
      (∀ h ∈ N, (h ∩ C).card ≤ 5) := by
    intro C C' hB hne
    constructor
    · intro h hh
      have h1 : (h ∩ K.V).card = 5 := by
        have h2 : h ∩ K.V = h.erase v := by
          rw [s.V_eq]
          ext x
          simp only [mem_inter, mem_erase]
          have := H.subset h (mem_sdiff.1 hh).1
          exact ⟨fun a => ⟨a.2.1, a.1⟩, fun a => ⟨a.2, a.1, this a.2⟩⟩
        rw [h2, card_erase_of_mem (hNv h hh), H.uniform h (mem_sdiff.1 hh).1]
      have h3 : h ∩ K.V ⊆ (h ∩ C) ∪ (h ∩ C') ∪ W := by
        intro x hx
        obtain ⟨hxh, hxV⟩ := mem_inter.1 hx
        obtain ⟨D, hD', hxD⟩ := K.isPartition_comps.mem_part hxV
        by_cases hb : K.Big D
        · have : D ∈ B := mem_filter.2 ⟨hD', hb⟩
          rw [hB, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hxh, hxD⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hxh, hxD⟩))
        · exact mem_union_right _ (mem_biUnion.2 ⟨D, mem_filter.2 ⟨hD', hb⟩, hxD⟩)
      have h4 := card_le_card h3
      have h5' := card_union_le ((h ∩ C) ∪ (h ∩ C')) W
      have h6 := card_union_le (h ∩ C) (h ∩ C')
      omega
    · intro h hh
      have hCB : C ∈ B := hB ▸ mem_insert_self _ _
      have h2 : h ∩ C ⊆ h.erase v := by
        intro x hx
        obtain ⟨hxh, hxC⟩ := mem_inter.1 hx
        have : x ∈ K.V := comp_subset (mem_filter.1 hCB).1 hxC
        rw [s.V_eq] at this
        exact mem_erase.2 ⟨(mem_erase.1 this).1, hxh⟩
      have := card_le_card h2
      rwa [card_erase_of_mem (hNv h hh), H.uniform h (mem_sdiff.1 hh).1] at this
  -- separation through the other component
  have hsep : ∀ C C' : Finset ℕ, B = {C, C'} → C ≠ C' → ∀ f ∈ N, ∀ g ∈ N, ∀ h ∈ N,
      f ≠ g → h ≠ f → h ≠ g → (h ∩ C').Nonempty → Sep H K C f g := by
    intro C C' hB hne f hf g hg h hh hfg hhf hhg hne' Q hQ hfQ hgQ
    have hCB : C ∈ B := hB ▸ mem_insert_self _ _
    have hC'B : C' ∈ B := hB ▸ mem_insert_of_mem (mem_singleton_self _)
    refine forced_apart s (mem_filter.1 hCB).1 (f := f) (g := g) (fun _ => h)
      (fun e he hef heg => ?_) hQ hfQ hgQ
    have : e = h := by
      by_contra hne''
      have h4 : ({e, f, g, h} : Finset (Finset ℕ)) ⊆ N := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨he, hf, hg, hh⟩
      have h5' : ({e, f, g, h} : Finset (Finset ℕ)).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · rw [mem_singleton]; exact hhg.symm
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hfg, hhf.symm⟩
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hef, heg, hne''⟩
      have := card_le_card h4
      omega
    exact ⟨C', hC'B, hne.symm, this.symm, this ▸ hne'⟩
  -- every component with an edge meets two constraints
  have htwo : ∀ C ∈ B, ∀ h ∈ N, ¬ (h ∩ C).Nonempty → ∀ f ∈ N, f ≠ h → (f ∩ C).Nonempty := by
    intro C hC h hh hhC f hf hfh
    by_contra hfC
    have h1 := lemmaB s hcon hc (U := {C}) (singleton_subset_iff.2 (mem_filter.1 hC).1)
      (fun D hD' => by rw [mem_singleton.1 hD']; exact (mem_filter.1 hC).2) (singleton_nonempty C)
    have h2 : H.touching K {C} ⊆ (N.erase h).erase f := by
      intro e he
      obtain ⟨heN, D, hD', hne'⟩ := mem_filter.1 he
      rw [mem_singleton.1 hD'] at hne'
      exact mem_erase.2 ⟨fun a => hfC (a ▸ hne'), mem_erase.2 ⟨fun a => hhC (a ▸ hne'), heN⟩⟩
    have h3 := card_le_card h2
    rw [card_erase_of_mem (mem_erase.2 ⟨hfh, hf⟩), card_erase_of_mem hh, hNc, card_singleton] at *
    omega
  -- the third constraint
  have hthird : ∀ f ∈ N, ∀ g ∈ N, f ≠ g → ∃ h ∈ N, h ≠ f ∧ h ≠ g := by
    intro f hf g hg hfg
    have : (((N.erase f).erase g).card) = 1 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hfg.symm, hg⟩), card_erase_of_mem hf, hNc]
    obtain ⟨h, hh⟩ := card_pos.1 (by omega : 0 < ((N.erase f).erase g).card)
    obtain ⟨h1, h2⟩ := mem_erase.1 hh
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    exact ⟨h, h4, h3, h1⟩
  -- at most one constraint has a long trace
  have hamo : ∀ C C' : Finset ℕ, B = {C, C'} → C ≠ C' → ∀ t : ℕ, t + W.card < 5 →
      (∀ f ∈ N, ∀ g ∈ N, Sep H K C f g → (f ∩ C).card ≤ t ∨ (g ∩ C).card ≤ t) →
      ∀ f ∈ N, ∀ g ∈ N, f ≠ g → t < (f ∩ C).card → t < (g ∩ C).card → False := by
    intro C C' hB hne t ht hT f hf g hg hfg hft hgt
    have hC'B : C' ∈ B := hB ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨h, hh, hhf, hhg⟩ := hthird f hf g hg hfg
    by_cases hmeet : (h ∩ C').Nonempty
    · have := hT f hf g hg (hsep C C' hB hne f hf g hg h hh hfg hhf hhg hmeet)
      omega
    · have h1 := (hkey C C' hB hne).1 h hh
      rw [not_nonempty_iff_eq_empty.1 hmeet, card_empty] at h1
      have hgC' := htwo C' hC'B h hh hmeet g hg hhg.symm
      have := hT h hh f hf (hsep C C' hB hne h hh f hf g hg hhf hhg.symm hfg.symm hgC')
      omega
  -- the defects of the two components
  have htwoD : ∀ C C' : Finset ℕ, B = {C, C'} → C ≠ C' →
      (K.restrict C).defect + (K.restrict C').defect + 3 * (W.card : ℤ) ≤ 24 := by
    intro C C' hB hne
    have h1 : ∑ D ∈ B, (K.restrict D).defect
        = (K.restrict C).defect + (K.restrict C').defect := by
      rw [hB, sum_pair hne]
    have h2 : (W.card : ℤ) = ∑ C ∈ S, (C.card : ℤ) := by
      have : W.card = ∑ C ∈ S, C.card := by
        refine card_biUnion fun a ha b hb hab => ?_
        exact K.isPartition_comps.disj (mem_filter.1 ha).1 (mem_filter.1 hb).1 hab
      exact_mod_cast this
    have h3 : ((H.E \ K.E).card : ℤ) = 3 := by exact_mod_cast hNc
    omega
  -- traces on a set of six vertices
  have hdisj : ∀ (C f g : Finset ℕ), C.card = 6 → Disjoint (f ∩ C) (g ∩ C) →
      (f ∩ C).card + (g ∩ C).card ≤ 6 := by
    intro C f g h6 h
    rw [← card_union_of_disjoint h, ← h6]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  -- one-edge components
  have hone : ∀ C ∈ B, (K.restrict C).E.card = 1 → ∃ F, (K.restrict C).E = {F} ∧ F = C ∧
      C.card = 6 ∧ (K.restrict C).defect = 12 ∧
      (∀ f g : Finset ℕ, Sep H K C f g → Disjoint (f ∩ C) (g ∩ C)) := by
    intro C hC h1
    have hC' := (mem_filter.1 hC).1
    obtain ⟨F, hF⟩ := card_eq_one.1 h1
    have hFm : F ∈ (K.restrict C).E := hF ▸ mem_singleton_self _
    have hFC : F = C := by
      have hcon' := connected_iff.1 (connected_restrict hC')
      have hFne : F.Nonempty := card_pos.1 (by rw [(K.restrict C).uniform F hFm]; omega)
      refine hcon'.2 F (mem_restrict_E.1 hFm).2 hFne fun e he => ?_
      rw [hF, mem_singleton] at he
      exact Or.inl (he ▸ Subset.refl _)
    have h6 : C.card = 6 := hFC ▸ (K.restrict C).uniform F hFm
    refine ⟨F, hF, hFC, h6, ?_, fun f g hfg => ?_⟩
    · unfold defect
      rw [h1]
      simp [h6]
    · refine disjoint_left.2 fun x hxf hxg => ?_
      obtain ⟨hxf, hxC⟩ := mem_inter.1 hxf
      have hxg := (mem_inter.1 hxg).1
      obtain ⟨Q, hQ, hxQ⟩ := lemmaA (critical_restrict s.crit hC') hFm (hFC.symm ▸ hxC)
      exact hfg Q hQ ⟨x, mem_inter.2 ⟨hxf, hxQ⟩⟩ ⟨x, mem_inter.2 ⟨hxg, hxQ⟩⟩
  -- the pair gadget bounds the shorter of two separated traces
  have hgad : ∀ C ∈ B, (K.restrict C).E.card ≠ 1 → ∀ f ∈ N, ∀ g ∈ N, Sep H K C f g →
      3 * ((f ∩ C).card : ℤ) ≤ (K.restrict C).defect - 6 ∨
      3 * ((g ∩ C).card : ℤ) ≤ (K.restrict C).defect - 6 := by
    intro C hC h1 f hf g hg hfg
    have hC' := (mem_filter.1 hC).1
    have hD9 : (9 : ℤ) ≤ (K.restrict C).defect := by
      have := hIH C hC
      split at this <;> omega
    by_contra hbad
    push Not at hbad
    obtain ⟨hbf, hbg⟩ := hbad
    have h5C : ∀ h ∈ N, (h ∩ C).card ≤ 5 := by
      intro h hh
      obtain ⟨C', hne, hB⟩ : ∃ C', C ≠ C' ∧ B = {C, C'} := by
        obtain ⟨a, b, hab, hB⟩ := card_eq_two.1 hBc
        rw [hB, mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl
        · exact ⟨b, hab, hB⟩
        · exact ⟨a, hab.symm, by rw [hB, pair_comm]⟩
      exact (hkey C C' hB hne).2 h hh
    have hmem : ∀ h ∈ N, ∀ a ∈ h ∩ C,
        (∃ e ∈ (K.restrict C).E, a ∈ e) ∧ (K.restrict C).deg a ≤ 2 := by
      intro h hh a ha
      obtain ⟨hah, haC⟩ := mem_inter.1 ha
      refine ⟨K.exists_edge_of_big hC' (mem_filter.1 hC).2 haC, ?_⟩
      have h2 := deg_comp s hC' haC
      have h3 := hΔ a (comp_sub_V s hC' haC)
      have h4 : 0 < ((H.E \ K.E).filter (fun h => a ∈ h)).card :=
        card_pos.2 ⟨h, mem_filter.2 ⟨hh, hah⟩⟩
      omega
    set μ := min (f ∩ C).card (g ∩ C).card with hμ
    have hμ1 : 1 ≤ μ := by omega
    have hμ5 : μ < 6 := by
      have := h5C f hf
      omega
    obtain ⟨C', hcon', hc', hΔ', hτ', hm', hD'⟩ := pair_gadget (K.restrict C)
      (connected_restrict hC') (critical_restrict s.crit hC') (comp_deg_le s hΔ hC')
      (f ∩ C) (g ∩ C) (hmem f hf) (hmem g hg)
      (fun Q hQ a b => hfg Q hQ (a.mono (inter_subset_inter_right inter_subset_left))
        (b.mono (inter_subset_inter_right inter_subset_left)))
      μ hμ1 hμ5 (min_le_left _ _) (min_le_right _ _)
    have h2 := hcomp C hC
    have h3 := hlt C hC
    have h4 := ih C' (by omega) hcon' hc' hΔ' (by omega)
    rw [if_neg (by omega)] at h4
    push_cast at hD'
    omega
  -- one of the two components is a single edge
  obtain ⟨C, C', hne, hB, hC1⟩ : ∃ C C', C ≠ C' ∧ B = {C, C'} ∧ (K.restrict C).E.card = 1 := by
    obtain ⟨a, b, hab, hB⟩ := card_eq_two.1 hBc
    have haB : a ∈ B := hB ▸ mem_insert_self _ _
    have hbB : b ∈ B := hB ▸ mem_insert_of_mem (mem_singleton_self _)
    have hB' : B = {b, a} := by rw [hB, pair_comm]
    by_cases ha1 : (K.restrict a).E.card = 1
    · exact ⟨a, b, hab, hB, ha1⟩
    by_cases hb1 : (K.restrict b).E.card = 1
    · exact ⟨b, a, hab.symm, hB', hb1⟩
    exfalso
    have hDa : (9 : ℤ) ≤ (K.restrict a).defect := by
      have := hIH a haB
      split at this <;> omega
    have hDb : (9 : ℤ) ≤ (K.restrict b).defect := by
      have := hIH b hbB
      split at this <;> omega
    have hsumD := htwoD a b hB hab
    have h3a : (3 : ℤ) ∣ (K.restrict a).defect := by unfold defect; omega
    have h3b : (3 : ℤ) ∣ (K.restrict b).defect := by unfold defect; omega
    obtain ⟨ta, hta⟩ : ∃ t : ℕ, 3 * (t : ℤ) = (K.restrict a).defect - 6 :=
      ⟨(((K.restrict a).defect - 6) / 3).toNat, by omega⟩
    obtain ⟨tb, htb⟩ : ∃ t : ℕ, 3 * (t : ℤ) = (K.restrict b).defect - 6 :=
      ⟨(((K.restrict b).defect - 6) / 3).toNat, by omega⟩
    have hamoa := hamo a b hB hab ta (by omega) fun f hf g hg h => by
      rcases hgad a haB ha1 f hf g hg h with h' | h'
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hamob := hamo b a hB' hab.symm tb (by omega) fun f hf g hg h => by
      rcases hgad b hbB hb1 f hf g hg h with h' | h'
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    obtain ⟨h, hh, ha', hb'⟩ : ∃ h ∈ N, (h ∩ a).card ≤ ta ∧ (h ∩ b).card ≤ tb := by
      by_contra hcontra
      push Not at hcontra
      obtain ⟨f, g, h, hfg, hfh, hgh, hNe⟩ := card_eq_three.1 hNc
      have hf : f ∈ N := by rw [hNe]; simp
      have hg : g ∈ N := by rw [hNe]; simp
      have hh : h ∈ N := by rw [hNe]; simp
      have cf : ta < (f ∩ a).card ∨ tb < (f ∩ b).card := by
        by_cases hx : (f ∩ a).card ≤ ta
        · exact Or.inr (hcontra f hf hx)
        · exact Or.inl (by omega)
      have cg : ta < (g ∩ a).card ∨ tb < (g ∩ b).card := by
        by_cases hx : (g ∩ a).card ≤ ta
        · exact Or.inr (hcontra g hg hx)
        · exact Or.inl (by omega)
      have ch : ta < (h ∩ a).card ∨ tb < (h ∩ b).card := by
        by_cases hx : (h ∩ a).card ≤ ta
        · exact Or.inr (hcontra h hh hx)
        · exact Or.inl (by omega)
      rcases cf with cf | cf <;> rcases cg with cg | cg <;> rcases ch with ch | ch
      all_goals first
        | exact hamoa f hf g hg hfg cf cg
        | exact hamoa f hf h hh hfh cf ch
        | exact hamoa g hg h hh hgh cg ch
        | exact hamob f hf g hg hfg cf cg
        | exact hamob f hf h hh hfh cf ch
        | exact hamob g hg h hh hgh cg ch
    have := (hkey a b hB hab).1 h hh
    omega
  have hCB : C ∈ B := hB ▸ mem_insert_self _ _
  have hC'B : C' ∈ B := hB ▸ mem_insert_of_mem (mem_singleton_self _)
  have hB' : B = {C', C} := by rw [hB, pair_comm]
  obtain ⟨F, hF, hFC, h6, hD12, hdis⟩ := hone C hCB hC1
  have hsumD := htwoD C C' hB hne
  -- the traces at `C` are pairwise disjoint and one has at least three vertices
  have hmain : (∀ f ∈ N, ∀ g ∈ N, f ≠ g → Disjoint (f ∩ C) (g ∩ C)) ∧
      ∃ f ∈ N, 3 ≤ (f ∩ C).card := by
    obtain ⟨f0, g0, h0, hfg0, hfh0, hgh0, hNe⟩ := card_eq_three.1 hNc
    have hf0 : f0 ∈ N := by rw [hNe]; simp
    have hg0 : g0 ∈ N := by rw [hNe]; simp
    have hh0 : h0 ∈ N := by rw [hNe]; simp
    by_cases hC'1 : (K.restrict C').E.card = 1
    · -- both components are single edges: impossible
      exfalso
      obtain ⟨_, _, _, h6', hD12', hdis'⟩ := hone C' hC'B hC'1
      have hW0 : W.card = 0 := by omega
      have hmeet : ∀ X Y : Finset ℕ, B = {X, Y} → X ≠ Y → X.card = 6 → Y.card = 6 →
          (∀ f g : Finset ℕ, Sep H K X f g → Disjoint (f ∩ X) (g ∩ X)) →
          (∀ f g : Finset ℕ, Sep H K Y f g → Disjoint (f ∩ Y) (g ∩ Y)) →
          ∀ h ∈ N, (h ∩ Y).Nonempty := by
        intro X Y hXY hXYne hX6 hY6 hdX hdY h hh
        by_contra hhY
        have hYB : Y ∈ B := hXY ▸ mem_insert_of_mem (mem_singleton_self _)
        have hYX : B = {Y, X} := by rw [hXY, pair_comm]
        have hXB : X ∈ B := hXY ▸ mem_insert_self _ _
        have h1 := (hkey X Y hXY hXYne).1 h hh
        rw [not_nonempty_iff_eq_empty.1 hhY, card_empty, hW0] at h1
        have hcard : (N.erase h).card = 2 := by rw [card_erase_of_mem hh, hNc]
        obtain ⟨f, g, hfg, hfge⟩ := card_eq_two.1 hcard
        have hfm : f ∈ N.erase h := hfge ▸ mem_insert_self _ _
        have hgm : g ∈ N.erase h := hfge ▸ mem_insert_of_mem (mem_singleton_self _)
        obtain ⟨hfh, hf⟩ := mem_erase.1 hfm
        obtain ⟨hgh, hg⟩ := mem_erase.1 hgm
        have hfY := htwo Y hYB h hh hhY f hf hfh
        have hgY := htwo Y hYB h hh hhY g hg hgh
        have d1 := hdisj X h f hX6 (hdX _ _ (hsep X Y hXY hXYne h hh f hf g hg hfh.symm
          hgh hfg.symm hgY))
        have d2 := hdisj X h g hX6 (hdX _ _ (hsep X Y hXY hXYne h hh g hg f hf hgh.symm
          hfh hfg hfY))
        have hhX : (h ∩ X).Nonempty := card_pos.1 (by omega)
        have d3 := hdisj Y f g hY6 (hdY _ _ (hsep Y X hYX hXYne.symm f hf g hg h hh hfg
          hfh.symm hgh.symm hhX))
        have k1 := (hkey X Y hXY hXYne).1 f hf
        have k2 := (hkey X Y hXY hXYne).1 g hg
        omega
      have m' := hmeet C C' hB hne h6 h6' hdis hdis'
      have m := hmeet C' C hB' hne.symm h6' h6 hdis' hdis
      have d : ∀ X Y : Finset ℕ, B = {X, Y} → X ≠ Y → X.card = 6 →
          (∀ f g : Finset ℕ, Sep H K X f g → Disjoint (f ∩ X) (g ∩ X)) →
          (∀ h ∈ N, (h ∩ Y).Nonempty) →
          (f0 ∩ X).card + (g0 ∩ X).card + (h0 ∩ X).card ≤ 6 := by
        intro X Y hXY hXYne hX6 hdX hY
        have d1 := hdX _ _ (hsep X Y hXY hXYne f0 hf0 g0 hg0 h0 hh0 hfg0 hfh0.symm hgh0.symm
          (hY h0 hh0))
        have d2 := hdX _ _ (hsep X Y hXY hXYne f0 hf0 h0 hh0 g0 hg0 hfh0 hfg0.symm hgh0
          (hY g0 hg0))
        have d3 := hdX _ _ (hsep X Y hXY hXYne g0 hg0 h0 hh0 f0 hf0 hgh0 hfg0 hfh0
          (hY f0 hf0))
        have hd : Disjoint ((f0 ∩ X) ∪ (g0 ∩ X)) (h0 ∩ X) := disjoint_union_left.2 ⟨d2, d3⟩
        rw [← card_union_of_disjoint d1, ← card_union_of_disjoint hd, ← hX6]
        exact card_le_card (union_subset (union_subset inter_subset_right inter_subset_right)
          inter_subset_right)
      have s1 := d C C' hB hne h6 hdis m'
      have s2 := d C' C hB' hne.symm h6' hdis' m
      have k1 := (hkey C C' hB hne).1 f0 hf0
      have k2 := (hkey C C' hB hne).1 g0 hg0
      have k3 := (hkey C C' hB hne).1 h0 hh0
      omega
    · -- the other component is larger
      have hD9 : (9 : ℤ) ≤ (K.restrict C').defect := by
        have := hIH C' hC'B
        split at this <;> omega
      have h3 : (3 : ℤ) ∣ (K.restrict C').defect := by unfold defect; omega
      obtain ⟨t, ht⟩ : ∃ t : ℕ, 3 * (t : ℤ) = (K.restrict C').defect - 6 :=
        ⟨(((K.restrict C').defect - 6) / 3).toNat, by omega⟩
      have htW : t + W.card ≤ 2 := by omega
      have hamo' := hamo C' C hB' hne.symm t (by omega) fun f hf g hg h => by
        rcases hgad C' hC'B hC'1 f hf g hg h with h' | h'
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      obtain ⟨f, hf, g, hg, hfg, hft, hgt⟩ : ∃ f ∈ N, ∃ g ∈ N, f ≠ g ∧
          (f ∩ C').card ≤ t ∧ (g ∩ C').card ≤ t := by
        by_cases a : (f0 ∩ C').card ≤ t
        · by_cases b : (g0 ∩ C').card ≤ t
          · exact ⟨f0, hf0, g0, hg0, hfg0, a, b⟩
          by_cases c : (h0 ∩ C').card ≤ t
          · exact ⟨f0, hf0, h0, hh0, hfh0, a, c⟩
          exact (hamo' g0 hg0 h0 hh0 hgh0 (by omega) (by omega)).elim
        · by_cases b : (g0 ∩ C').card ≤ t
          · by_cases c : (h0 ∩ C').card ≤ t
            · exact ⟨g0, hg0, h0, hh0, hgh0, b, c⟩
            exact (hamo' f0 hf0 h0 hh0 hfh0 (by omega) (by omega)).elim
          exact (hamo' f0 hf0 g0 hg0 hfg0 (by omega) (by omega)).elim
      obtain ⟨h, hh, hhf, hhg⟩ := hthird f hf g hg hfg
      have kf := (hkey C C' hB hne).1 f hf
      have kg := (hkey C C' hB hne).1 g hg
      have kh := (hkey C C' hB hne).1 h hh
      have hhC' : (h ∩ C').Nonempty := by
        by_contra hhC'
        rw [not_nonempty_iff_eq_empty.1 hhC', card_empty] at kh
        have hgC' := htwo C' hC'B h hh hhC' g hg hhg.symm
        have d1 := hdisj C h f h6 (hdis _ _ (hsep C C' hB hne h hh f hf g hg hhf hhg.symm
          hfg.symm hgC'))
        omega
      have dfg := hdisj C f g h6 (hdis _ _ (hsep C C' hB hne f hf g hg h hh hfg hhf hhg hhC'))
      have hgC' : (g ∩ C').Nonempty := by
        by_contra hgC'
        rw [not_nonempty_iff_eq_empty.1 hgC', card_empty] at kg
        omega
      have hfC' : (f ∩ C').Nonempty := by
        by_contra hfC'
        rw [not_nonempty_iff_eq_empty.1 hfC', card_empty] at kf
        omega
      have d1 := hdis _ _ (hsep C C' hB hne f hf g hg h hh hfg hhf hhg hhC')
      have d2 := hdis _ _ (hsep C C' hB hne f hf h hh g hg hhf.symm hfg.symm hhg.symm hgC')
      have d3 := hdis _ _ (hsep C C' hB hne g hg h hh f hf hhg.symm hfg hhf.symm hfC')
      refine ⟨fun a ha b hb hab => ?_, f, hf, by omega⟩
      have hthr : ∀ x ∈ N, x = f ∨ x = g ∨ x = h := by
        intro x hx
        by_contra hx'
        push Not at hx'
        have h4 : ({x, f, g, h} : Finset (Finset ℕ)) ⊆ N := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨hx, hf, hg, hh⟩
        have h5' : ({x, f, g, h} : Finset (Finset ℕ)).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · rw [mem_singleton]; exact hhg.symm
          · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hfg, hhf.symm⟩
          · simp only [mem_insert, mem_singleton, not_or]; exact hx'
        have := card_le_card h4
        omega
      rcases hthr a ha with rfl | rfl | rfl <;> rcases hthr b hb with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact d1
        | exact d1.symm
        | exact d2
        | exact d2.symm
        | exact d3
        | exact d3.symm
  -- conclude with the edge `F = C`
  have hFK : F ∈ K.E := (mem_restrict_E.1 (hF ▸ mem_singleton_self F)).1
  have hFH : F ∈ H.E := s.E_sub_H hFK
  have hC' := (mem_filter.1 hCB).1
  refine ⟨F, hFH, fun x hx => ?_, fun e he heF hmeet => ?_, ?_⟩
  · have hxC : x ∈ C := hFC ▸ hx
    have h1 := deg_comp s hC' hxC
    have h2 : (K.restrict C).deg x ≤ 1 := by
      unfold deg
      exact (card_filter_le _ _).trans hC1.le
    have h3 : (N.filter (fun h => x ∈ h)).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha, hxa⟩ := mem_filter.1 ha
      obtain ⟨hb, hxb⟩ := mem_filter.1 hb
      by_contra hab
      exact disjoint_left.1 (hmain.1 a ha b hb hab) (mem_inter.2 ⟨hxa, hxC⟩)
        (mem_inter.2 ⟨hxb, hxC⟩)
    rw [← hNdef] at h1
    omega
  · by_cases heK : e ∈ K.E
    · obtain ⟨x, hx⟩ := hmeet
      obtain ⟨hxe, hxF⟩ := mem_inter.1 hx
      have hxC : x ∈ C := hFC ▸ hxF
      have : e ∈ (K.restrict C).E :=
        mem_restrict_E.2 ⟨heK, (comp_closed hC').sub_of_mem heK hxe hxC⟩
      rw [hF, mem_singleton] at this
      exact absurd this heF
    · exact hNv e (mem_sdiff.2 ⟨he, heK⟩)
  · obtain ⟨f, hf, h3⟩ := hmain.2
    exact ⟨f, (mem_sdiff.1 hf).1, hNv f hf, hFC.symm ▸ h3⟩

/-- A connected critical 6-uniform hypergraph with `Δ ≤ 3` and `m = 2τ - 1` has `D ≥ 9`, and
`D ≥ 12` unless `m = 3`. -/
theorem defect_ge_six (H : HypergraphK 6) (hcon : H.Connected) (hc : H.Critical)
    (hΔ : ∀ v ∈ H.V, H.deg v ≤ 3) (hm : H.E.card + 1 = 2 * H.τ) :
    (if H.E.card = 3 then 9 else 12) ≤ H.defect := by
  classical
  induction hn : H.E.card using Nat.strong_induction_on generalizing H with
  | _ m IH =>
    subst hn
    have ih : Below H.E.card := fun G hG a b c d => IH _ hG G a b c d rfl
    by_cases h1 : H.E.card = 1
    · have := two_k_le_defect_of_one h1
      rw [if_neg (by omega)]
      omega
    by_cases h3 : H.E.card = 3
    · have := three_edges_card h3 (by omega)
      rw [if_pos h3]
      unfold defect
      rw [h3]
      omega
    have h5 : 5 ≤ H.E.card := by omega
    rw [if_neg h3]
    by_contra hlt
    have h3d : (3 : ℤ) ∣ H.defect := by unfold defect; omega
    have hD : H.defect ≤ 9 := by omega
    set T := H.V.filter (fun x => H.deg x = 3) with hT
    -- at most three vertices of degree three
    have hT3 : T.card ≤ 3 := by
      rcases T.eq_empty_or_nonempty with h | ⟨v0, hv0⟩
      · rw [h]; simp
      obtain ⟨hv0V, hv0d⟩ := mem_filter.1 hv0
      obtain ⟨F, hF, hF2, hFv, g, hg, hvg, hg3⟩ :=
        typeI hcon hc hΔ hm h5 hD ih hv0V hv0d
      have hgF : g ≠ F := by
        intro h
        have := hF2 v0 (h ▸ hvg)
        omega
      have hsub : T ⊆ g \ F := by
        intro u hu
        obtain ⟨huV, hud⟩ := mem_filter.1 hu
        have huF : u ∉ F := fun h => by
          have := hF2 u h
          omega
        obtain ⟨F', hF', hF2', hFv', _⟩ := typeI hcon hc hΔ hm h5 hD ih huV hud
        have hFF : F' = F := by
          by_contra hne
          by_cases hmeet : (F' ∩ F).Nonempty
          · have h1' := hFv F' hF' hne hmeet
            have := hF2' v0 h1'
            omega
          · have hd : Disjoint F F' := by
              rw [disjoint_iff_inter_eq_empty, inter_comm]
              exact not_nonempty_iff_eq_empty.1 hmeet
            have hsubV : F ∪ F' ⊆ H.V := union_subset (H.subset F hF) (H.subset F' hF')
            have h12 : (12 : ℤ) ≤ H.defect := by
              rw [defect_eq_sum]
              have h1' : ∑ x ∈ F ∪ F', (1 : ℤ) ≤ ∑ x ∈ F ∪ F', (3 - (H.deg x : ℤ)) := by
                refine sum_le_sum fun x hx => ?_
                rcases mem_union.1 hx with h | h
                · have := hF2 x h
                  omega
                · have := hF2' x h
                  omega
              have h2' : ∑ x ∈ F ∪ F', (3 - (H.deg x : ℤ)) ≤ ∑ x ∈ H.V, (3 - (H.deg x : ℤ)) := by
                refine sum_le_sum_of_subset_of_nonneg hsubV fun x hx _ => ?_
                have := hΔ x hx
                omega
              rw [sum_const, card_union_of_disjoint hd, H.uniform F hF, H.uniform F' hF'] at h1'
              simp only [nsmul_eq_mul, mul_one] at h1'
              push_cast at h1'
              omega
            omega
        refine mem_sdiff.2 ⟨?_, huF⟩
        exact hFv' g hg (hFF.symm ▸ hgF) (hFF.symm ▸ card_pos.1 (by omega))
      have h1' := card_le_card hsub
      have h2' := card_sdiff_add_card_inter g F
      rw [H.uniform g hg] at h2'
      omega
    -- counting
    have hcount : (H.V.card : ℤ) ≤ H.defect + T.card := by
      rw [defect_eq_sum]
      have h1' : ∑ x ∈ H.V, (1 : ℤ)
          ≤ ∑ x ∈ H.V, ((3 - (H.deg x : ℤ)) + if H.deg x = 3 then 1 else 0) := by
        refine sum_le_sum fun x hx => ?_
        have := hΔ x hx
        split <;> omega
      rw [sum_add_distrib, sum_boole, sum_const] at h1'
      simpa using h1'
    have : H.defect = 3 * (H.V.card : ℤ) - 6 * H.E.card := rfl
    omega

/-- **`6 τ ≤ n + m`** for 6-uniform hypergraphs with maximum degree at most 3. -/
theorem six_tau_le (H : HypergraphK 6) (hΔ : ∀ v ∈ H.V, H.deg v ≤ 3) :
    6 * H.τ ≤ H.V.card + H.E.card := by
  classical
  obtain ⟨K, hV, hE, hc, hτ⟩ := exists_critical H
  have hΔK : ∀ v ∈ K.V, K.deg v ≤ 3 := fun v hv => by
    refine le_trans (card_le_card fun e he => ?_) (hΔ v (hV ▸ hv))
    obtain ⟨he, hve⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨hE he, hve⟩
  have hP := K.isPartition_comps
  have hcomp : ∀ C ∈ K.comps, 6 * (K.restrict C).τ ≤ C.card + (K.restrict C).E.card := by
    intro C hC
    have hcon := connected_restrict hC
    have hcr := critical_restrict hc hC
    have hΔC : ∀ v ∈ (K.restrict C).V, (K.restrict C).deg v ≤ 3 := fun v hv => by
      refine le_trans (card_le_card fun e he => ?_) (hΔK v (comp_subset hC hv))
      obtain ⟨he, hve⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨(mem_restrict_E.1 he).1, hve⟩
    have hC' := lemmaC _ hcon hcr
    have h0 := defect_nonneg hΔC
    have hdef : (K.restrict C).defect = 3 * (C.card : ℤ) - 6 * (K.restrict C).E.card := rfl
    by_cases h : (K.restrict C).E.card + 1 = 2 * (K.restrict C).τ
    · have := defect_ge_six _ hcon hcr hΔC h
      split at this <;> omega
    · omega
  have h := sum_le_sum hcomp
  rw [← mul_sum, hP.sum_τ, sum_add_distrib, hP.sum_card_V, hP.sum_card_E] at h
  have := card_le_card hE
  rw [hV] at h
  omega

/-- the statement previously assumed from Henning–Yeo -/
theorem hy_thm9_consequence : HY_Thm9_consequence := fun H hΔ =>
  six_tau_le H fun _ hv => le_trans (Finset.le_sup (f := H.deg) hv) hΔ

end HypergraphK

import Hypergraph5.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Floor
import Mathlib.Logic.Relation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Basic facts about τ, deletion, components and additivity
-/

namespace Hypergraph

variable {H : Hypergraph}

@[ext] theorem ext' {G H : Hypergraph} (hV : G.V = H.V) (hE : G.E = H.E) : G = H := by
  cases G; cases H; simp only at hV hE; subst hV hE; rfl

theorem edge_nonempty {e : Finset ℕ} (he : e ∈ H.E) : e.Nonempty := by
  rw [← Finset.card_pos, H.uniform e he]; decide

/-! ## τ -/

theorem mem_transversals {T : Finset ℕ} : T ∈ H.transversals ↔ H.IsTransversal T := by
  simp only [transversals, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem τ_le {T : Finset ℕ} (h : H.IsTransversal T) : H.τ ≤ T.card :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_transversals.2 h))

/-- a minimum transversal -/
def MinT (H : Hypergraph) (T : Finset ℕ) : Prop := H.IsTransversal T ∧ T.card = H.τ

theorem exists_minT (H : Hypergraph) : ∃ T, H.MinT T := by
  have h := Finset.min'_mem _ (H.transversals_nonempty.image Finset.card)
  obtain ⟨T, hT, hc⟩ := Finset.mem_image.1 h
  exact ⟨T, mem_transversals.1 hT, hc⟩

theorem le_τ {k : ℕ} (h : ∀ T, H.IsTransversal T → k ≤ T.card) : k ≤ H.τ := by
  obtain ⟨T, hT, hc⟩ := H.exists_minT
  exact hc ▸ h T hT

/-- τ is monotone under adding edges -/
theorem τ_mono {G H : Hypergraph} (hV : G.V = H.V) (hE : G.E ⊆ H.E) : G.τ ≤ H.τ := by
  obtain ⟨T, hT, hc⟩ := H.exists_minT
  exact hc ▸ τ_le ⟨hV ▸ hT.1, fun e he => hT.2 e (hE he)⟩

theorem τ_delE_le (e : Finset ℕ) : (H.delE e).τ ≤ H.τ :=
  τ_mono rfl (Finset.erase_subset _ _)

theorem τ_le_delV {v : ℕ} (hv : v ∈ H.V) : H.τ ≤ (H.delV v).τ + 1 := by
  obtain ⟨T, hT, hc⟩ := (H.delV v).exists_minT
  have h : H.IsTransversal (insert v T) := by
    refine ⟨Finset.insert_subset hv (hT.1.trans (Finset.erase_subset _ _)), fun e he => ?_⟩
    by_cases hve : v ∈ e
    · exact ⟨v, Finset.mem_inter.2 ⟨hve, Finset.mem_insert_self _ _⟩⟩
    · obtain ⟨w, hw⟩ := hT.2 e (Finset.mem_filter.2 ⟨he, hve⟩)
      rw [Finset.mem_inter] at hw
      exact ⟨w, Finset.mem_inter.2 ⟨hw.1, Finset.mem_insert_of_mem hw.2⟩⟩
  exact (τ_le h).trans (hc ▸ Finset.card_insert_le _ _)

theorem τ_le_delE {e : Finset ℕ} (he : e ∈ H.E) : H.τ ≤ (H.delE e).τ + 1 := by
  obtain ⟨T, hT, hc⟩ := (H.delE e).exists_minT
  obtain ⟨v, hv⟩ := H.edge_nonempty he
  have h : H.IsTransversal (insert v T) := by
    refine ⟨Finset.insert_subset (H.subset e he hv) hT.1, fun f hf => ?_⟩
    by_cases hfe : f = e
    · exact ⟨v, Finset.mem_inter.2 ⟨hfe ▸ hv, Finset.mem_insert_self _ _⟩⟩
    · obtain ⟨w, hw⟩ := hT.2 f (Finset.mem_erase.2 ⟨hfe, hf⟩)
      rw [Finset.mem_inter] at hw
      exact ⟨w, Finset.mem_inter.2 ⟨hw.1, Finset.mem_insert_of_mem hw.2⟩⟩
  exact (τ_le h).trans (hc ▸ Finset.card_insert_le _ _)

theorem τ_of_E_empty (h : H.E = ∅) : H.τ = 0 := by
  have : H.IsTransversal ∅ := ⟨Finset.empty_subset _, fun e he => by simp [h] at he⟩
  simpa using τ_le this

/-! ## restriction to a set of vertices -/

/-- the sub-hypergraph induced on `S` -/
def restrict (H : Hypergraph) (S : Finset ℕ) : Hypergraph where
  V := S
  E := H.E.filter (fun e => e ⊆ S)
  subset _ he := (Finset.mem_filter.1 he).2
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

@[simp] theorem restrict_V (S : Finset ℕ) : (H.restrict S).V = S := rfl

theorem mem_restrict_E {S e : Finset ℕ} : e ∈ (H.restrict S).E ↔ e ∈ H.E ∧ e ⊆ S :=
  Finset.mem_filter

/-- no edge leaves `S` partially -/
def Closed (H : Hypergraph) (S : Finset ℕ) : Prop := ∀ e ∈ H.E, e ⊆ S ∨ Disjoint e S

theorem Closed.mono {G H : Hypergraph} (hE : G.E ⊆ H.E) {S : Finset ℕ} (h : H.Closed S) :
    G.Closed S := fun e he => h e (hE he)

theorem Closed.sub_of_mem {S e : Finset ℕ} (h : H.Closed S) (he : e ∈ H.E) {x : ℕ}
    (hx : x ∈ e) (hxS : x ∈ S) : e ⊆ S := by
  rcases h e he with h | h
  · exact h
  · exact absurd hxS (Finset.disjoint_left.1 h hx)

/-! ## additivity over a partition into closed sets -/

/-- `P` is a partition of the vertex set into closed sets -/
structure IsPartition (H : Hypergraph) (P : Finset (Finset ℕ)) : Prop where
  disj : (P : Set (Finset ℕ)).PairwiseDisjoint id
  closed : ∀ C ∈ P, H.Closed C
  cover : P.biUnion id = H.V

namespace IsPartition

variable {P : Finset (Finset ℕ)}

theorem mem_part (hP : H.IsPartition P) {x : ℕ} (hx : x ∈ H.V) : ∃ C ∈ P, x ∈ C := by
  rw [← hP.cover, Finset.mem_biUnion] at hx; exact hx

theorem part_subset (hP : H.IsPartition P) {C : Finset ℕ} (hC : C ∈ P) : C ⊆ H.V := by
  rw [← hP.cover]; exact Finset.subset_biUnion_of_mem id hC

theorem eq_of_mem (hP : H.IsPartition P) {C D : Finset ℕ} (hC : C ∈ P) (hD : D ∈ P) {x : ℕ}
    (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  by_contra h
  exact Finset.disjoint_left.1 (hP.disj hC hD h) hxC hxD

theorem edge_part (hP : H.IsPartition P) {e : Finset ℕ} (he : e ∈ H.E) : ∃ C ∈ P, e ⊆ C := by
  obtain ⟨x, hx⟩ := H.edge_nonempty he
  obtain ⟨C, hC, hxC⟩ := hP.mem_part (H.subset e he hx)
  exact ⟨C, hC, (hP.closed C hC).sub_of_mem he hx hxC⟩

theorem sum_card_V (hP : H.IsPartition P) : ∑ C ∈ P, C.card = H.V.card := by
  rw [← hP.cover, Finset.card_biUnion hP.disj]; rfl

theorem sum_card_E (hP : H.IsPartition P) : ∑ C ∈ P, (H.restrict C).E.card = H.E.card := by
  have hd : (P : Set (Finset ℕ)).PairwiseDisjoint (fun C => (H.restrict C).E) := by
    intro C hC D hD hne
    refine Finset.disjoint_left.2 fun e heC heD => ?_
    obtain ⟨he, h1⟩ := mem_restrict_E.1 heC
    obtain ⟨_, h2⟩ := mem_restrict_E.1 heD
    obtain ⟨x, hx⟩ := H.edge_nonempty he
    exact hne (hP.eq_of_mem hC hD (h1 hx) (h2 hx))
  rw [← Finset.card_biUnion hd]
  congr 1
  ext e
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨C, _, he⟩; exact (mem_restrict_E.1 he).1
  · intro he
    obtain ⟨C, hC, h⟩ := hP.edge_part he
    exact ⟨C, hC, mem_restrict_E.2 ⟨he, h⟩⟩

/-- gluing transversals of the parts -/
theorem isTransversal_biUnion (hP : H.IsPartition P) {T : Finset ℕ → Finset ℕ}
    (hT : ∀ C ∈ P, (H.restrict C).IsTransversal (T C)) : H.IsTransversal (P.biUnion T) := by
  constructor
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.1 hx
    exact hP.part_subset hC ((hT C hC).1 hxC)
  · intro e he
    obtain ⟨C, hC, h⟩ := hP.edge_part he
    obtain ⟨x, hx⟩ := (hT C hC).2 e (mem_restrict_E.2 ⟨he, h⟩)
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_biUnion.2 ⟨C, hC, hx.2⟩⟩⟩

theorem isTransversal_inter (hP : H.IsPartition P) {T : Finset ℕ} (hT : H.IsTransversal T)
    {C : Finset ℕ} (_hC : C ∈ P) : (H.restrict C).IsTransversal (T ∩ C) := by
  refine ⟨Finset.inter_subset_right, fun e he => ?_⟩
  obtain ⟨he, h⟩ := mem_restrict_E.1 he
  obtain ⟨x, hx⟩ := hT.2 e he
  rw [Finset.mem_inter] at hx
  exact ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_inter.2 ⟨hx.2, h hx.1⟩⟩⟩

theorem sum_card_inter_le (hP : H.IsPartition P) (T : Finset ℕ) :
    ∑ C ∈ P, (T ∩ C).card ≤ T.card := by
  have hd : (P : Set (Finset ℕ)).PairwiseDisjoint (fun C => T ∩ C) := fun C hC D hD hne =>
    (hP.disj hC hD hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hd]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_left)

theorem sum_τ (hP : H.IsPartition P) : ∑ C ∈ P, (H.restrict C).τ = H.τ := by
  apply le_antisymm
  · obtain ⟨T, hT, hc⟩ := H.exists_minT
    calc ∑ C ∈ P, (H.restrict C).τ ≤ ∑ C ∈ P, (T ∩ C).card :=
          Finset.sum_le_sum fun C hC => τ_le (hP.isTransversal_inter hT hC)
      _ ≤ T.card := hP.sum_card_inter_le T
      _ = H.τ := hc
  · have h : ∀ C : Finset ℕ, ∃ T, (H.restrict C).MinT T := fun C => (H.restrict C).exists_minT
    choose T hT using h
    calc H.τ ≤ (P.biUnion T).card := τ_le (hP.isTransversal_biUnion fun C _ => (hT C).1)
      _ ≤ ∑ C ∈ P, (T C).card := Finset.card_biUnion_le
      _ = ∑ C ∈ P, (H.restrict C).τ := Finset.sum_congr rfl fun C _ => (hT C).2

/-- the union of minimum transversals of the parts has at most τ elements -/
theorem card_biUnion_le_τ (hP : H.IsPartition P) {T : Finset ℕ → Finset ℕ}
    (hT : ∀ C ∈ P, (H.restrict C).MinT (T C)) : (P.biUnion T).card ≤ H.τ := by
  rw [← hP.sum_τ]
  exact Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun C hC => (hT C hC).2))

end IsPartition

/-! ## components -/

theorem Linked.symm' {u w : ℕ} (h : H.Linked u w) : H.Linked w u := by
  obtain ⟨e, he, h1, h2⟩ := h; exact ⟨e, he, h2, h1⟩

theorem reach_symm {u w : ℕ} (h : Relation.ReflTransGen H.Linked u w) :
    Relation.ReflTransGen H.Linked w u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head hbc.symm' ih

theorem mem_compOf {v w : ℕ} :
    w ∈ H.compOf v ↔ w ∈ H.V ∧ Relation.ReflTransGen H.Linked v w := by
  classical simp [compOf]

theorem mem_compOf_self {v : ℕ} (hv : v ∈ H.V) : v ∈ H.compOf v := mem_compOf.2 ⟨hv, .refl⟩

theorem compOf_subset (v : ℕ) : H.compOf v ⊆ H.V := fun _ h => (mem_compOf.1 h).1

theorem closed_compOf (v : ℕ) : H.Closed (H.compOf v) := by
  intro e he
  by_cases h : Disjoint e (H.compOf v)
  · exact Or.inr h
  · obtain ⟨x, hxe, hx⟩ := Finset.not_disjoint_iff.1 h
    refine Or.inl fun y hy => mem_compOf.2 ⟨H.subset e he hy, ?_⟩
    exact (mem_compOf.1 hx).2.tail ⟨e, he, hxe, hy⟩

theorem compOf_subset_of_closed {S : Finset ℕ} (hS : H.Closed S) {v : ℕ} (hv : v ∈ S) :
    H.compOf v ⊆ S := by
  intro w hw
  have h := (mem_compOf.1 hw).2
  clear hw
  induction h with
  | refl => exact hv
  | tail _ hbc ih =>
    obtain ⟨e, he, hb, hc⟩ := hbc
    exact hS.sub_of_mem he hb ih hc

theorem compOf_eq_of_mem {v w : ℕ} (hw : w ∈ H.compOf v) : H.compOf w = H.compOf v := by
  obtain ⟨_, h⟩ := mem_compOf.1 hw
  ext x
  simp only [mem_compOf]
  exact and_congr_right fun _ => ⟨fun hx => h.trans hx, fun hx => (reach_symm h).trans hx⟩

theorem mem_comps {C : Finset ℕ} : C ∈ H.comps ↔ ∃ v ∈ H.V, H.compOf v = C :=
  Finset.mem_image

theorem compOf_mem_comps {v : ℕ} (hv : v ∈ H.V) : H.compOf v ∈ H.comps :=
  mem_comps.2 ⟨v, hv, rfl⟩

theorem comp_eq_compOf {C : Finset ℕ} (hC : C ∈ H.comps) {x : ℕ} (hx : x ∈ C) :
    C = H.compOf x := by
  obtain ⟨v, _, rfl⟩ := mem_comps.1 hC
  exact (compOf_eq_of_mem hx).symm

theorem comp_nonempty {C : Finset ℕ} (hC : C ∈ H.comps) : C.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.1 hC
  exact ⟨v, mem_compOf_self hv⟩

theorem comp_subset {C : Finset ℕ} (hC : C ∈ H.comps) : C ⊆ H.V := by
  obtain ⟨v, _, rfl⟩ := mem_comps.1 hC
  exact compOf_subset v

theorem comp_closed {C : Finset ℕ} (hC : C ∈ H.comps) : H.Closed C := by
  obtain ⟨v, _, rfl⟩ := mem_comps.1 hC
  exact closed_compOf v

/-- a component has no proper nonempty closed subset -/
theorem comp_minimal {C S : Finset ℕ} (hC : C ∈ H.comps) (hSC : S ⊆ C) (hS : H.Closed S)
    (hne : S.Nonempty) : S = C := by
  obtain ⟨x, hx⟩ := hne
  refine Finset.Subset.antisymm hSC ?_
  rw [comp_eq_compOf hC (hSC hx)]
  exact compOf_subset_of_closed hS hx

theorem isPartition_comps (H : Hypergraph) : H.IsPartition H.comps where
  disj C hC D hD hne := by
    refine Finset.disjoint_left.2 fun x hxC hxD => hne ?_
    rw [comp_eq_compOf hC hxC, comp_eq_compOf hD hxD]
  closed _ hC := comp_closed hC
  cover := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun C hC => comp_subset hC) ?_
    intro x hx
    exact Finset.mem_biUnion.2 ⟨_, compOf_mem_comps hx, mem_compOf_self hx⟩

theorem connected_iff : H.Connected ↔
    H.V.Nonempty ∧ ∀ S ⊆ H.V, S.Nonempty → H.Closed S → S = H.V := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := Finset.card_eq_one.1 h
    have hCV : C = H.V := by
      have := H.isPartition_comps.cover
      rwa [hC, Finset.singleton_biUnion] at this
    have hCmem : C ∈ H.comps := by rw [hC]; exact Finset.mem_singleton_self _
    exact ⟨hCV ▸ comp_nonempty hCmem,
      fun S hS hne hcl => hCV ▸ comp_minimal hCmem (hCV ▸ hS) hcl hne⟩
  · rintro ⟨⟨v, hv⟩, h⟩
    have key : ∀ w ∈ H.V, H.compOf w = H.V := fun w hw =>
      h _ (compOf_subset w) ⟨w, mem_compOf_self hw⟩ (closed_compOf w)
    refine Finset.card_eq_one.2 ⟨H.V, Finset.Subset.antisymm ?_ ?_⟩
    · intro C hC
      obtain ⟨w, hw, rfl⟩ := mem_comps.1 hC
      exact Finset.mem_singleton.2 (key w hw)
    · intro C hC
      rw [Finset.mem_singleton] at hC
      exact hC ▸ key v hv ▸ compOf_mem_comps hv

/-- a component, taken on its own, is connected -/
theorem connected_restrict {C : Finset ℕ} (hC : C ∈ H.comps) : (H.restrict C).Connected := by
  refine connected_iff.2 ⟨comp_nonempty hC, fun S hS hne hcl => ?_⟩
  refine comp_minimal hC hS (fun e he => ?_) hne
  rcases comp_closed hC e he with h | h
  · exact hcl e (mem_restrict_E.2 ⟨he, h⟩)
  · exact Or.inr (h.mono_right hS)

/-- a component of `G` avoiding `z` stays connected in any `G'` retaining its edges -/
theorem comp_persists {G G' : Hypergraph} {C : Finset ℕ} (hC : C ∈ G.comps)
    (hV : C ⊆ G'.V) (hE : ∀ e ∈ G.E, e ⊆ C → e ∈ G'.E) {x : ℕ} (hx : x ∈ C) :
    C ⊆ G'.compOf x := by
  have hcl : G.Closed (C ∩ G'.compOf x) := by
    intro e he
    rcases comp_closed hC e he with h | h
    · rcases closed_compOf (H := G') x e (hE e he h) with h' | h'
      · exact Or.inl (Finset.subset_inter h h')
      · exact Or.inr (h'.mono_right Finset.inter_subset_right)
    · exact Or.inr (h.mono_right Finset.inter_subset_left)
  have := comp_minimal hC Finset.inter_subset_left hcl
    ⟨x, Finset.mem_inter.2 ⟨hx, mem_compOf_self (hV hx)⟩⟩
  intro y hy
  rw [← this] at hy
  exact (Finset.mem_inter.1 hy).2

/-- the component contains an edge -/
def Big (H : Hypergraph) (C : Finset ℕ) : Prop := (H.restrict C).E.Nonempty

/-- in a component containing an edge, every vertex lies in an edge of that component -/
theorem exists_edge_of_big {C : Finset ℕ} (hC : C ∈ H.comps) (hb : H.Big C) {w : ℕ}
    (hw : w ∈ C) : ∃ e ∈ (H.restrict C).E, w ∈ e := by
  by_contra h
  push Not at h
  have hcl : H.Closed {w} := by
    intro e he
    refine Or.inr (Finset.disjoint_singleton_right.2 fun hwe => ?_)
    exact h e (mem_restrict_E.2 ⟨he, (comp_closed hC).sub_of_mem he hwe hw⟩) hwe
  have h1 := comp_minimal hC (Finset.singleton_subset_iff.2 hw) hcl (Finset.singleton_nonempty _)
  obtain ⟨e, he⟩ := hb
  have h2 := Finset.card_le_card (mem_restrict_E.1 he).2
  rw [H.uniform e (mem_restrict_E.1 he).1, ← h1, Finset.card_singleton] at h2
  omega

end Hypergraph

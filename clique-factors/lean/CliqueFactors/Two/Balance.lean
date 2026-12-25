import CliqueFactors.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Balancing a bipartition of a graph of maximum degree at most two
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {α : Type*} {F : SimpleGraph α}

/-- `S` is independent -/
def Ind (F : SimpleGraph α) (S : Finset α) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ F.Adj u v

theorem Ind.sub {S T : Finset α} (h : Ind F T) (hs : S ⊆ T) : Ind F S :=
  fun u hu v hv => h u (hs hu) v (hs hv)

theorem Ind.ins {S : Finset α} (h : Ind F S) {a : α} (ha : ∀ u ∈ S, ¬ F.Adj a u) :
    Ind F (insert a S) := by
  intro u hu v hv huv
  rcases mem_insert.1 hu with e1 | hu <;> rcases mem_insert.1 hv with e2 | hv
  · rw [e1, e2] at huv; exact F.irrefl huv
  · rw [e1] at huv; exact ha v hv huv
  · rw [e2] at huv; exact ha u hu huv.symm
  · exact h u hu v hv huv

/-- one unit of imbalance can be moved from the larger side -/
theorem bip_shift {B P Q : Finset α} (hP : Ind F P) (hQ : Ind F Q) (hd : Disjoint P Q)
    (hu : P ∪ Q = B) (hdeg : ∀ v ∈ B, (B.filter (F.Adj v)).card ≤ 2) (hlt : Q.card < P.card) :
    ∃ P' Q', Ind F P' ∧ Ind F Q' ∧ Disjoint P' Q' ∧ P' ∪ Q' = B ∧ P'.card + 1 = P.card := by
  set good : Finset α → Prop := fun C =>
    C ⊆ B ∧ (∀ u ∈ C, ∀ v ∈ B, F.Adj u v → v ∈ C) ∧ (C ∩ Q).card < (C ∩ P).card with hgood
  have hPB : P ⊆ B := hu ▸ subset_union_left
  have hQB : Q ⊆ B := hu ▸ subset_union_right
  have hB : good B := by
    refine ⟨Subset.refl _, fun _ _ v hv _ => hv, ?_⟩
    rwa [inter_eq_right.2 hPB, inter_eq_right.2 hQB]
  obtain ⟨C, hC, hmin⟩ := exists_min_image (B.powerset.filter good) card
    ⟨B, mem_filter.2 ⟨mem_powerset_self _, hB⟩⟩
  obtain ⟨-, hCB, hcl, hex⟩ := mem_filter.1 hC
  have small : ∀ D, good D → C.card ≤ D.card := fun D hD =>
    hmin D (mem_filter.2 ⟨mem_powerset.2 hD.1, hD⟩)
  have Cne : C.Nonempty := by
    rcases C.eq_empty_or_nonempty with h | h
    · rw [h] at hex; simp at hex
    · exact h
  have split : ∀ R ⊆ C, ∀ S : Finset α, (R ∩ S).card + ((C \ R) ∩ S).card = (C ∩ S).card := by
    intro R hR S
    rw [← card_union_of_disjoint]
    · congr 1
      rw [← union_inter_distrib_right, union_sdiff_of_subset hR]
    · exact disjoint_sdiff.mono inter_subset_left inter_subset_left
  have conn : (F.induce (C : Set α)).Connected := by
    haveI : Nonempty (C : Set α) := Cne.to_subtype
    refine ⟨fun u v => ?_⟩
    obtain ⟨R, memR⟩ : ∃ R : Finset α, ∀ w, w ∈ R ↔
        w ∈ C ∧ ∃ h : w ∈ (C : Set α), (F.induce (C : Set α)).Reachable u ⟨w, h⟩ :=
      ⟨C.filter fun w => ∃ h : w ∈ (C : Set α), (F.induce (C : Set α)).Reachable u ⟨w, h⟩,
        fun w => mem_filter⟩
    have RC : R ⊆ C := fun w hw => ((memR w).1 hw).1
    have uR : u.1 ∈ R := (memR _).2 ⟨u.2, u.2, .refl _⟩
    have Rcl : ∀ a ∈ R, ∀ b ∈ B, F.Adj a b → b ∈ R := by
      intro a ha b hb hab
      obtain ⟨haC, _, hr⟩ := (memR _).1 ha
      have hbC := hcl a haC b hb hab
      refine (memR _).2 ⟨hbC, hbC, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact hab
    have R'cl : ∀ a ∈ C \ R, ∀ b ∈ B, F.Adj a b → b ∈ C \ R := by
      intro a ha b hb hab
      obtain ⟨haC, haR⟩ := mem_sdiff.1 ha
      refine mem_sdiff.2 ⟨hcl a haC b hb hab, fun hbR => haR ?_⟩
      exact Rcl b hbR a (hCB haC) hab.symm
    have hRne : R = C := by
      by_contra hne
      have h1 := split R RC P
      have h2 := split R RC Q
      have lt1 : R.card < C.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨RC, hne⟩)
      have lt2 : (C \ R).card < C.card := by
        refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun e => ?_⟩)
        have : u.1 ∈ C \ R := e.symm ▸ u.2
        exact (mem_sdiff.1 this).2 uR
      have h3 : (R ∩ Q).card < (R ∩ P).card ∨ ((C \ R) ∩ Q).card < ((C \ R) ∩ P).card := by
        omega
      rcases h3 with h | h
      · exact absurd (small R ⟨RC.trans hCB, Rcl, h⟩) (by omega)
      · exact absurd (small (C \ R) ⟨sdiff_subset.trans hCB, R'cl, h⟩) (by omega)
    have : v.1 ∈ R := hRne ▸ v.2
    obtain ⟨_, _, hr⟩ := (memR _).1 this
    exact hr
  -- count the edges from the smaller side
  have edges : C.card ≤ 2 * (C ∩ Q).card + 1 := by
    have h := conn.card_vert_le_card_edgeSet_add_one
    have h1 : Nat.card (C : Set α) = C.card := by simp
    set T := ((C ∩ Q).sigma fun q => B.filter (F.Adj q)).image fun x => s(x.1, x.2) with hT
    have h2 : Nat.card (F.induce (C : Set α)).edgeSet ≤ T.card := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective
        (fun e => (⟨e.1.map Subtype.val, ?_⟩ : T)) fun e e' h => ?_
      · obtain ⟨e, he⟩ := e
        induction e using Sym2.ind with
        | _ a b =>
          have hab : F.Adj a.1 b.1 := he
          have aC : a.1 ∈ C := a.2
          have bC : b.1 ∈ C := b.2
          simp only [Sym2.map_mk, hT, mem_image, mem_sigma, mem_inter, mem_filter]
          rcases mem_union.1 (hu ▸ hCB aC : a.1 ∈ P ∪ Q) with ha | ha
          · rcases mem_union.1 (hu ▸ hCB bC : b.1 ∈ P ∪ Q) with hb | hb
            · exact absurd hab (hP _ ha _ hb)
            · exact ⟨⟨b.1, a.1⟩, ⟨⟨bC, hb⟩, hCB aC, hab.symm⟩, Sym2.eq_swap⟩
          · exact ⟨⟨a.1, b.1⟩, ⟨⟨aC, ha⟩, hCB bC, hab⟩, rfl⟩
      · exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.1 h))
    have h3 : T.card ≤ 2 * (C ∩ Q).card := by
      refine card_image_le.trans ?_
      rw [card_sigma, mul_comm]
      exact sum_le_card_nsmul _ _ 2 fun q hq => hdeg q (hCB (mem_inter.1 hq).1)
    omega
  have parts : (C ∩ P).card + (C ∩ Q).card = C.card := by
    rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, hu, inter_eq_left.2 hCB]
  refine ⟨(P \ C) ∪ (C ∩ Q), (Q \ C) ∪ (C ∩ P), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hP a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1 hab
    · exact (mem_sdiff.1 ha).2
        (hcl b (mem_inter.1 hb).1 a (hPB (mem_sdiff.1 ha).1) hab.symm)
    · exact (mem_sdiff.1 hb).2 (hcl a (mem_inter.1 ha).1 b (hPB (mem_sdiff.1 hb).1) hab)
    · exact hQ a (mem_inter.1 ha).2 b (mem_inter.1 hb).2 hab
  · intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hQ a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1 hab
    · exact (mem_sdiff.1 ha).2
        (hcl b (mem_inter.1 hb).1 a (hQB (mem_sdiff.1 ha).1) hab.symm)
    · exact (mem_sdiff.1 hb).2 (hcl a (mem_inter.1 ha).1 b (hQB (mem_sdiff.1 hb).1) hab)
    · exact hP a (mem_inter.1 ha).2 b (mem_inter.1 hb).2 hab
  · rw [disjoint_left]
    intro a ha hb
    have : a ∈ P → a ∉ Q := fun h => disjoint_left.1 hd h
    simp only [mem_union, mem_sdiff, mem_inter] at ha hb
    tauto
  · ext a
    have : a ∈ C → a ∈ B := fun h => hCB h
    have : a ∈ B ↔ a ∈ P ∨ a ∈ Q := by rw [← hu, mem_union]
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rw [card_union_of_disjoint (disjoint_sdiff_self_left.mono_right inter_subset_left)]
    have h := card_sdiff_add_card_inter P C
    rw [inter_comm] at h
    omega

/-- a bipartite graph of maximum degree at most two on `2k` vertices splits into two independent
`k`-sets -/
theorem balance {B : Finset α} {k : ℕ} (hB : B.card = 2 * k)
    (hdeg : ∀ v ∈ B, (B.filter (F.Adj v)).card ≤ 2) (P Q : Finset α) (hP : Ind F P)
    (hQ : Ind F Q) (hd : Disjoint P Q) (hu : P ∪ Q = B) :
    ∃ P' Q', Ind F P' ∧ Ind F Q' ∧ Disjoint P' Q' ∧ P' ∪ Q' = B ∧ P'.card = k ∧ Q'.card = k := by
  have key : ∀ n (P Q : Finset α), Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = B →
      P.card = k + n →
      ∃ P' Q', Ind F P' ∧ Ind F Q' ∧ Disjoint P' Q' ∧ P' ∪ Q' = B ∧ P'.card = k ∧ Q'.card = k := by
    intro n
    induction n with
    | zero =>
      intro P Q hP hQ hd hu hc
      have := card_union_of_disjoint hd
      rw [hu] at this
      exact ⟨P, Q, hP, hQ, hd, hu, by omega, by omega⟩
    | succ n ih =>
      intro P Q hP hQ hd hu hc
      have := card_union_of_disjoint hd
      rw [hu] at this
      obtain ⟨P', Q', hP', hQ', hd', hu', hc'⟩ := bip_shift hP hQ hd hu hdeg (by omega)
      exact ih P' Q' hP' hQ' hd' hu' (by omega)
  have := card_union_of_disjoint hd
  rw [hu] at this
  rcases Nat.lt_or_ge P.card k with h | h
  · exact key (Q.card - k) Q P hQ hP hd.symm (by rwa [union_comm]) (by omega)
  · exact key (P.card - k) P Q hP hQ hd hu (by omega)

end CliqueFactors

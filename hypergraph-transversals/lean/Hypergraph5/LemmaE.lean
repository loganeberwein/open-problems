import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Lemma E: `α ≥ 2|V| / (Δ + 1 + ω)`, by averaging over the maximum independent sets
-/

namespace LemmaE

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- the independent sets -/
def indeps : Finset (Finset V) := univ.filter fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b

/-- the maximum independent sets -/
def maxIndeps : Finset (Finset V) :=
  (indeps G).filter fun S => ∀ T ∈ indeps G, T.card ≤ S.card

theorem mem_indeps {S : Finset V} : S ∈ indeps G ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b := by
  simp [indeps]

theorem mem_maxIndeps {S : Finset V} :
    S ∈ maxIndeps G ↔ S ∈ indeps G ∧ ∀ T ∈ indeps G, T.card ≤ S.card := mem_filter

theorem maxIndeps_nonempty : (maxIndeps G).Nonempty := by
  obtain ⟨S, hS, hm⟩ := exists_max_image (indeps G) card ⟨∅, by simp [mem_indeps]⟩
  exact ⟨S, (mem_maxIndeps G).2 ⟨hS, hm⟩⟩

/-- **The counting inequality**: for every vertex `v`, summed over all maximum independent sets `S`,
`(ω + 1) [v ∈ S] + |S ∩ N(v)|` is at least twice the number of such sets. -/
theorem count (ω : ℕ) (hω : G.CliqueFree (ω + 1)) (v : V) :
    2 * (maxIndeps G).card
      ≤ ∑ S ∈ maxIndeps G, ((if v ∈ S then ω + 1 else 0) + (S.filter (G.Adj v)).card) := by
  set N : Finset V := insert v (univ.filter (G.Adj v)) with hN
  have hfib : ∀ T ∈ (maxIndeps G).image (· \ N),
      2 * ((maxIndeps G).filter fun S => S \ N = T).card
        ≤ ∑ S ∈ (maxIndeps G).filter (fun S => S \ N = T),
          ((if v ∈ S then ω + 1 else 0) + (S.filter (G.Adj v)).card) := by
    intro T hT
    obtain ⟨S₀, hS₀, hS₀T⟩ := mem_image.1 hT
    have hS₀i := (mem_indeps G).1 ((mem_maxIndeps G).1 hS₀).1
    have hTind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b := by
      intro a ha b hb
      rw [← hS₀T] at ha hb
      exact hS₀i a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1
    have hTN : ∀ a ∈ T, a ∉ N := by
      intro a ha; rw [← hS₀T] at ha; exact (mem_sdiff.1 ha).2
    set W := N.filter (fun w => ∀ t ∈ T, ¬ G.Adj w t) with hW
    have hins : ∀ I ⊆ W, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → T ∪ I ∈ indeps G := by
      intro I hI hIi
      refine (mem_indeps G).2 fun a ha b hb hab => ?_
      rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
      · exact hTind a ha b hb hab
      · exact (mem_filter.1 (hI hb)).2 a ha hab.symm
      · exact (mem_filter.1 (hI ha)).2 b hb hab
      · exact hIi a ha b hb hab
    have hcardTI : ∀ I ⊆ W, (T ∪ I).card = T.card + I.card := fun I hI =>
      card_union_of_disjoint (disjoint_left.2 fun a ha haI => hTN a ha (mem_filter.1 (hI haI)).1)
    have hvW : v ∈ W := by
      refine mem_filter.2 ⟨mem_insert_self _ _, fun t ht hvt => hTN t ht ?_⟩
      exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hvt⟩)
    have hsplit : ∀ S ∈ maxIndeps G, S \ N = T → S = T ∪ (S ∩ N) ∧ S ∩ N ⊆ W := by
      intro S hS hST
      refine ⟨by rw [← hST, sdiff_union_inter], fun w hw => ?_⟩
      refine mem_filter.2 ⟨(mem_inter.1 hw).2, fun t ht => ?_⟩
      rw [← hST] at ht
      exact (mem_indeps G).1 ((mem_maxIndeps G).1 hS).1 w (mem_inter.1 hw).1 t (mem_sdiff.1 ht).1
    by_cases hcl : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → G.Adj a b
    · have hWω : W.card ≤ ω := by
        by_contra h
        obtain ⟨U, hUW, hU⟩ := exists_subset_card_eq (s := W) (n := ω + 1) (by omega)
        exact hω U ⟨fun a ha b hb hab => hcl a (hUW ha) b (hUW hb) hab, hU⟩
      have hone : ∀ S ∈ maxIndeps G, S \ N = T → ∃ w ∈ W, S = insert w T := by
        intro S hS hST
        obtain ⟨hS1, hS2⟩ := hsplit S hS hST
        have hle : (S ∩ N).card ≤ 1 := by
          refine card_le_one.2 fun a ha b hb => ?_
          by_contra hab
          exact (mem_indeps G).1 ((mem_maxIndeps G).1 hS).1 a (mem_inter.1 ha).1 b
            (mem_inter.1 hb).1 (hcl a (hS2 ha) b (hS2 hb) hab)
        have h1 := ((mem_maxIndeps G).1 hS).2 _ (hins {v} (by simpa using hvW)
          (by simp))
        rw [hcardTI {v} (by simpa using hvW), card_singleton] at h1
        have h2 : S.card = T.card + (S ∩ N).card := by
          conv_lhs => rw [hS1]
          exact hcardTI _ hS2
        obtain ⟨w, hw⟩ := card_eq_one.1 (show (S ∩ N).card = 1 by omega)
        refine ⟨w, hS2 (by rw [hw]; exact mem_singleton_self _), ?_⟩
        rw [hS1, hw, union_comm]
        rfl
      have himg : (maxIndeps G).filter (fun S => S \ N = T) = W.image (fun w => insert w T) := by
        ext S
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨hS, hST⟩
          obtain ⟨w, hw, h⟩ := hone S hS hST
          exact ⟨w, hw, h.symm⟩
        · rintro ⟨w, hw, rfl⟩
          have hwN := (mem_filter.1 hw).1
          have hi : insert w T ∈ indeps G := by
            have := hins {w} (by simpa using hw) (by simp)
            rwa [union_comm] at this
          have hwT : w ∉ T := fun h => hTN w h hwN
          have hsd : insert w T \ N = T := by
            rw [insert_sdiff_of_mem _ hwN]
            exact sdiff_eq_self_of_disjoint (disjoint_left.2 hTN)
          obtain ⟨w', hw', h'⟩ := hone S₀ hS₀ hS₀T
          have hc : (insert w T).card = S₀.card := by
            rw [h', card_insert_of_notMem hwT,
              card_insert_of_notMem fun h => hTN w' h (mem_filter.1 hw').1]
          exact ⟨(mem_maxIndeps G).2 ⟨hi, fun U hU => hc ▸ ((mem_maxIndeps G).1 hS₀).2 U hU⟩, hsd⟩
      have hinj : Set.InjOn (fun w => insert w T) W := by
        intro a ha b hb h
        have haT : a ∉ T := fun h => hTN a h (mem_filter.1 ha).1
        have : a ∈ insert b T := by
          have h' : insert a T = insert b T := h
          rw [← h']; exact mem_insert_self _ _
        exact (mem_insert.1 this).resolve_right haT
      rw [himg, card_image_of_injOn hinj, sum_image hinj]
      have hf : ∀ w ∈ W, (if v ∈ insert w T then ω + 1 else 0) + ((insert w T).filter (G.Adj v)).card
          = if w = v then ω + 1 else 1 := by
        intro w hw
        have hvT : v ∉ T := fun h => hTN v h (mem_insert_self _ _)
        have hfT : T.filter (G.Adj v) = ∅ := filter_eq_empty_iff.2 fun t ht hvt =>
          hTN t ht (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hvt⟩))
        rw [filter_insert, hfT]
        by_cases h : w = v
        · subst h; simp
        · have hvw : G.Adj v w := hcl v hvW w hw (Ne.symm h)
          simp [hvw, h, hvT, Ne.symm h]
      rw [sum_congr rfl hf]
      have hsum : ∑ w ∈ W, (if w = v then ω + 1 else 1) = W.card + ω := by
        rw [← add_sum_erase W _ hvW, if_pos rfl,
          sum_congr rfl (fun w hw => if_neg (mem_erase.1 hw).1), sum_const, smul_eq_mul, mul_one,
          card_erase_of_mem hvW]
        have := card_pos.2 ⟨v, hvW⟩
        omega
      omega
    · push Not at hcl
      obtain ⟨a, ha, b, hb, hab, hnab⟩ := hcl
      have hbig : ∀ S ∈ (maxIndeps G).filter (fun S => S \ N = T),
          2 ≤ (if v ∈ S then ω + 1 else 0) + (S.filter (G.Adj v)).card := by
        intro S hS
        obtain ⟨hS, hST⟩ := mem_filter.1 hS
        obtain ⟨hS1, hS2⟩ := hsplit S hS hST
        have hpair : ({a, b} : Finset V) ⊆ W := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h1 := ((mem_maxIndeps G).1 hS).2 _ (hins {a, b} hpair (by
          intro x hx y hy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact G.irrefl
          · exact hnab
          · exact fun h => hnab h.symm
          · exact G.irrefl))
        rw [hcardTI _ hpair, card_pair hab] at h1
        have h2 : S.card = T.card + (S ∩ N).card := by
          conv_lhs => rw [hS1]
          exact hcardTI _ hS2
        have h3 : 2 ≤ (S ∩ N).card := by omega
        have hvS : v ∉ S := by
          intro hvS
          obtain ⟨x, hx, hxv⟩ := exists_mem_ne (show 1 < (S ∩ N).card by omega) v
          obtain ⟨hxS, hxN⟩ := mem_inter.1 hx
          rcases mem_insert.1 hxN with h | h
          · exact hxv h
          · exact (mem_indeps G).1 ((mem_maxIndeps G).1 hS).1 v hvS x hxS (mem_filter.1 h).2
        have hsub : S ∩ N ⊆ S.filter (G.Adj v) := by
          intro x hx
          obtain ⟨hxS, hxN⟩ := mem_inter.1 hx
          rcases mem_insert.1 hxN with h | h
          · exact absurd (h ▸ hxS) hvS
          · exact mem_filter.2 ⟨hxS, (mem_filter.1 h).2⟩
        rw [if_neg hvS, zero_add]
        exact h3.trans (card_le_card hsub)
      have := card_nsmul_le_sum _ _ _ hbig
      rw [smul_eq_mul, mul_comm] at this
      exact this
  have hmaps : ∀ S ∈ maxIndeps G, S \ N ∈ (maxIndeps G).image (· \ N) :=
    fun S hS => mem_image_of_mem _ hS
  rw [card_eq_sum_card_fiberwise hmaps, mul_sum,
    ← sum_fiberwise_of_maps_to hmaps
      (fun S => (if v ∈ S then ω + 1 else 0) + (S.filter (G.Adj v)).card)]
  exact sum_le_sum hfib

/-- **Lemma E**: a graph with maximum degree at most `Δ` and no `(ω+1)`-clique has an independent
set `S` with `2 |V| ≤ (Δ + 1 + ω) |S|`. -/
theorem lemmaE (Δ ω : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (hω : G.CliqueFree (ω + 1)) :
    ∃ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧
      2 * Fintype.card V ≤ (Δ + 1 + ω) * S.card := by
  obtain ⟨S₀, hS₀⟩ := maxIndeps_nonempty G
  refine ⟨S₀, (mem_indeps G).1 ((mem_maxIndeps G).1 hS₀).1, ?_⟩
  set M := maxIndeps G with hM
  have hα : ∀ S ∈ M, S.card = S₀.card := fun S hS =>
    le_antisymm (((mem_maxIndeps G).1 hS₀).2 _ ((mem_maxIndeps G).1 hS).1)
      (((mem_maxIndeps G).1 hS).2 _ ((mem_maxIndeps G).1 hS₀).1)
  have hlow : Fintype.card V * (2 * M.card)
      ≤ ∑ v, ∑ S ∈ M, ((if v ∈ S then ω + 1 else 0) + (S.filter (G.Adj v)).card) := by
    have := card_nsmul_le_sum univ _ _ fun v (_ : v ∈ univ) => count G ω hω v
    rwa [card_univ, smul_eq_mul] at this
  have hup : ∑ v, ∑ S ∈ M, ((if v ∈ S then ω + 1 else 0) + (S.filter (G.Adj v)).card)
      ≤ M.card * ((Δ + 1 + ω) * S₀.card) := by
    rw [sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun S hS => ?_
    have h1 : ∑ v, (if v ∈ S then ω + 1 else 0) = (ω + 1) * S.card := by
      rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ v, (S.filter (G.Adj v)).card = ∑ u ∈ S, G.degree u := by
      simp only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [G.adj_comm]
    have h3 : ∑ u ∈ S, G.degree u ≤ Δ * S.card := by
      rw [mul_comm, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun u _ => hΔ u
    rw [sum_add_distrib, h1, h2, ← hα S hS]
    calc (ω + 1) * S.card + ∑ u ∈ S, G.degree u ≤ (ω + 1) * S.card + Δ * S.card :=
          Nat.add_le_add_left h3 _
      _ = (Δ + 1 + ω) * S.card := by ring
  have hpos : 0 < M.card := card_pos.2 ⟨S₀, hS₀⟩
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc M.card * (2 * Fintype.card V) = Fintype.card V * (2 * M.card) := by ring
    _ ≤ _ := hlow.trans hup

end LemmaE

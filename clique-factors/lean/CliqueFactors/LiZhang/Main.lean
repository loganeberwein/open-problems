import CliqueFactors.LiZhang.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# The Li–Zhang theorem: Lemmas 3.3, 3.5, 4.1, the exchange chain, and the conclusion
-/

namespace CliqueFactors
namespace LiZhang

open Finset
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι}

/-- a ranking by non-decreasing degree together with the degree bounds -/
structure Ranked (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) : Prop where
  inj : Function.Injective ρ
  mono : ∀ a b, ρ a < ρ b → deg G univ a ≤ deg G univ b
  below : ∀ x, (univ.filter fun v => ρ v < ρ x).card = ρ x
  lt_card : ∀ x, ρ x < Fintype.card V
  low : ∀ x, ρ x + 1 < m → m + ρ x + 1 ≤ deg G univ x
  high : ∀ x, m ≤ ρ x → 2 * m ≤ deg G univ x
  mid : ∀ x, m ≤ ρ x + 1 → 2 * m ≤ deg G univ x + 1

variable {m : ℕ} {ρ : V → ℕ}

theorem card_uncovered (hf : Valid G f) : (cl f none).card = 3 := hf.1 none

theorem split_three {x : V} {S : Finset V} (h : S.card = 3) (hx : x ∈ S) :
    ∃ p q, x ≠ p ∧ x ≠ q ∧ p ≠ q ∧ S = {x, p, q} := by
  have : (S.erase x).card = 2 := by rw [card_erase_of_mem hx, h]
  obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 this
  have hp : p ∈ S.erase x := by rw [e]; simp
  have hq : q ∈ S.erase x := by rw [e]; simp
  exact ⟨p, q, (mem_erase.1 hp).1.symm, (mem_erase.1 hq).1.symm, hpq,
    by rw [← insert_erase hx, e]⟩

/-! ## Lemma 3.3 -/

theorem tile_count (S : Finset V) (hS : S.card = 3) (x : V) :
    deg G S x + (if deg G S x = 0 then 1 else 0) + (if deg G S x = 3 then 1 else 0)
      = 1 + (S.filter fun y => ∀ z ∈ S, z ≠ y → G.Adj x z).card := by
  set N := S.filter fun z => ¬ G.Adj x z with hN
  have hc : deg G S x + N.card = 3 := by
    have := card_filter_add_card_filter_not (s := S) (G.Adj x)
    rw [hS] at this
    exact this
  have hr : (S.filter fun y => ∀ z ∈ S, z ≠ y → G.Adj x z) = S.filter fun y => N ⊆ {y} := by
    refine filter_congr fun y _ => ⟨fun h z hz => ?_, fun h z hz hzy => ?_⟩
    · obtain ⟨hzS, hn⟩ := mem_filter.1 hz
      rw [mem_singleton]
      by_contra hne
      exact hn (h z hzS hne)
    · by_contra hn
      exact hzy (mem_singleton.1 (h (mem_filter.2 ⟨hz, hn⟩)))
  rw [hr]
  rcases Nat.lt_or_ge N.card 2 with h | h
  · rcases Nat.eq_zero_or_pos N.card with h0 | h0
    · have : (S.filter fun y => N ⊆ {y}) = S :=
        filter_true_of_mem fun y _ => by rw [card_eq_zero.1 h0]; exact empty_subset _
      rw [this, hS]
      have : deg G S x = 3 := by omega
      simp [this]
    · obtain ⟨a, ha⟩ := card_eq_one.1 (show N.card = 1 by omega)
      have haS : a ∈ S := by
        have : a ∈ N := by rw [ha]; simp
        exact (mem_filter.1 this).1
      have : (S.filter fun y => N ⊆ {y}) = {a} := by
        ext y
        rw [mem_filter, ha, singleton_subset_iff, mem_singleton, mem_singleton]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ haS, h.symm⟩⟩
      rw [this, card_singleton]
      have : deg G S x = 2 := by omega
      simp [this]
  · have : (S.filter fun y => N ⊆ {y}) = ∅ := by
      refine filter_false_of_mem fun y _ hy => ?_
      have := card_le_card hy
      rw [card_singleton] at this
      omega
    rw [this, card_empty]
    have : deg G S x = 0 ∨ deg G S x = 1 := by omega
    rcases this with h' | h' <;> simp [h']

theorem deg_self_le (S : Finset V) (x : V) (hx : x ∈ S) : deg G S x + 1 ≤ S.card := by
  have : S.filter (G.Adj x) ⊆ S.erase x := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    exact mem_erase.2 ⟨h2.ne', h1⟩
  have := card_le_card this
  rw [card_erase_of_mem hx] at this
  have := card_pos.2 ⟨x, hx⟩
  unfold deg
  omega

theorem lemma33 (hR : Ranked G m ρ) (hm : Fintype.card ι + 1 = m) (hm2 : 2 ≤ m)
    (hfac : ¬ HasCliqueFactor G 3) (hex : ∃ f : V → Option ι, Valid G f) :
    ∃ f : V → Option ι, Valid G f ∧ ∀ u ∈ cl f none, 2 * m ≤ deg G univ u := by
  obtain ⟨f, hfm, hmax⟩ := exists_max_image (univ.filter fun f : V → Option ι => Valid G f)
    (fun f => ∑ u ∈ cl f none, ρ u)
    (by obtain ⟨g, hg⟩ := hex; exact ⟨g, mem_filter.2 ⟨mem_univ _, hg⟩⟩)
  have hf : Valid G f := (mem_filter.1 hfm).2
  refine ⟨f, hf, ?_⟩
  -- what can be released has smaller rank
  set rel : V → ι → Finset V := fun x q =>
    (cl f (some q)).filter fun y => ∀ z ∈ cl f (some q), z ≠ y → G.Adj x z with hrel
  have relsub : ∀ x ∈ cl f none, ∀ q, ∀ y ∈ rel x q, ρ y < ρ x := by
    intro x hx q y hy
    obtain ⟨hyq, hadj⟩ := mem_filter.1 hy
    have fx : f x = none := mem_cl.1 hx
    have fy : f y = some q := mem_cl.1 hyq
    have hv := sw_valid hf fx fy hadj
    have le := hmax _ (mem_filter.2 ⟨mem_univ _, hv⟩)
    have yn : y ∉ (cl f none).erase x := fun h => by
      have := mem_cl.1 (mem_of_mem_erase h)
      rw [fy] at this
      exact absurd this (by simp)
    rw [sw_none fx fy, sum_insert yn, ← sum_erase_add _ _ hx] at le
    have : ρ y ≠ ρ x := fun h => by
      have := hR.inj h
      rw [this, fx] at fy
      exact absurd fy (by simp)
    omega
  have disj : ∀ x, (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (rel x) := by
    intro x q _ q' _ h
    refine disjoint_left.2 fun v hv hv' => h ?_
    have a := mem_cl.1 (mem_filter.1 hv).1
    have b := mem_cl.1 (mem_filter.1 hv').1
    rw [a] at b
    exact Option.some_injective _ b
  have relcard : ∀ x ∈ cl f none, (univ.biUnion (rel x)) ⊆ univ.filter fun v => ρ v < ρ x := by
    intro x hx v hv
    obtain ⟨q, _, h⟩ := mem_biUnion.1 hv
    exact mem_filter.2 ⟨mem_univ _, relsub x hx q v h⟩
  have relsum : ∀ x ∈ cl f none, ∑ q, (rel x q).card ≤ ρ x := by
    intro x hx
    rw [← card_biUnion (disj x), ← hR.below x]
    exact card_le_card (relcard x hx)
  -- inequality (3.1)
  have count : ∀ x, deg G univ x + (univ.filter fun q => deg G (cl f (some q)) x = 0).card
      + (univ.filter fun q => deg G (cl f (some q)) x = 3).card
      = deg G (cl f none) x + Fintype.card ι + ∑ q, (rel x q).card := by
    intro x
    have h := sum_congr (s₁ := (univ : Finset ι)) rfl fun q _ =>
      tile_count (G := G) (cl f (some q)) (hf.1 _) x
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h
    rw [card_filter, card_filter, deg_sum f x]
    have : ∑ q, (rel x q).card = ∑ q, ((cl f (some q)).filter
        fun y => ∀ z ∈ cl f (some q), z ≠ y → G.Adj x z).card := rfl
    omega
  have eU : ∀ x ∈ cl f none, deg G (cl f none) x ≤ 2 := fun x hx => by
    have := deg_self_le (G := G) _ x hx
    rw [card_uncovered hf] at this
    omega
  -- every vertex of rank `< m − 1` is covered
  have covered : ∀ x ∈ cl f none, m ≤ ρ x + 1 := by
    intro x hx
    by_contra hk
    have two : ∀ z ∈ cl f none, ρ z + 1 < m → deg G (cl f none) z = 2 ∧
        ∀ q, 0 < deg G (cl f (some q)) z := by
      intro z hz hz'
      have c := count z
      have l := hR.low z hz'
      have r := relsum z hz
      have e := eU z hz
      refine ⟨by omega, fun q => ?_⟩
      have : (univ.filter fun q => deg G (cl f (some q)) z = 0) = ∅ := card_eq_zero.1 (by omega)
      rw [filter_eq_empty_iff] at this
      exact Nat.pos_of_ne_zero (this (mem_univ q))
    obtain ⟨e2, all⟩ := two x hx (by omega)
    obtain ⟨p, q, n1, n2, n3, hU⟩ := split_three (card_uncovered hf) hx
    rw [hU, deg_three n1 n2 n3] at e2
    simp only [SimpleGraph.irrefl, if_false, zero_add] at e2
    have xp : G.Adj x p := by
      by_contra h; rw [if_neg h] at e2; split_ifs at e2 <;> omega
    have xq : G.Adj x q := by
      by_contra h; rw [if_neg h] at e2; split_ifs at e2 <;> omega
    have le1 := deg_uncovered_le hf hfac hU xp xq
    have hp : m ≤ ρ p + 1 := by
      by_contra h
      have := (two p (by rw [hU]; simp) (by omega)).1
      omega
    have hq : m ≤ ρ q + 1 := by
      by_contra h
      have := (two q (by rw [hU]; simp) (by omega)).1
      omega
    have ne : ρ p ≠ ρ q := fun h => n3 (hR.inj h)
    have s := lemma31_sum hf hfac hU n1 n2 n3 xp xq all
    have := hR.mid p hp
    have := hR.mid q hq
    rcases Nat.lt_or_ge (ρ p) m with h | h
    · have := hR.high q (by omega); omega
    · have := hR.high p h; omega
  intro x hx
  by_contra hD
  have xm : ρ x + 1 = m := by
    have := covered x hx
    have : ¬ m ≤ ρ x := fun h => hD (hR.high x h)
    omega
  have dx : deg G univ x + 1 = 2 * m := by
    have := hR.mid x (by omega); omega
  have highU : ∀ z ∈ cl f none, z ≠ x → 2 * m ≤ deg G univ z := by
    intro z hz hzx
    have := covered z hz
    have : ρ z ≠ ρ x := fun h => hzx (hR.inj h)
    exact hR.high z (by omega)
  have c := count x
  have r := relsum x hx
  have e := eU x hx
  -- each triangle contributes at most 2 + correction
  have upper : (∑ q, deg G (cl f (some q)) x)
      + 2 * (univ.filter fun q => deg G (cl f (some q)) x = 0).card
      ≤ 2 * Fintype.card ι + (univ.filter fun q => deg G (cl f (some q)) x = 3).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib,
      show 2 * Fintype.card ι = ∑ _q : ι, 2 by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm],
      ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have : deg G (cl f (some q)) x ≤ 3 := deg_le3 hf _ _
    split_ifs <;> omega
  have dsum := deg_sum (G := G) f x
  obtain ⟨p, q, n1, n2, n3, hU⟩ := split_three (card_uncovered hf) hx
  have hp := highU p (by rw [hU]; simp) n1.symm
  have hq := highU q (by rw [hU]; simp) n2.symm
  have e1 : deg G (cl f none) x = 1 := by
    have h1 : 1 ≤ deg G (cl f none) x := by omega
    by_contra h
    have e2 : deg G (cl f none) x = 2 := by omega
    have n0 : (univ.filter fun q => deg G (cl f (some q)) x = 0).card = 0 := by omega
    rw [card_eq_zero, filter_eq_empty_iff] at n0
    rw [hU, deg_three n1 n2 n3] at e2
    simp only [SimpleGraph.irrefl, if_false, zero_add] at e2
    have xp : G.Adj x p := by
      by_contra h; rw [if_neg h] at e2; split_ifs at e2 <;> omega
    have xq : G.Adj x q := by
      by_contra h; rw [if_neg h] at e2; split_ifs at e2 <;> omega
    have s := lemma31_sum hf hfac hU n1 n2 n3 xp xq fun t => Nat.pos_of_ne_zero (n0 (mem_univ t))
    omega
  have n00 : (univ.filter fun q => deg G (cl f (some q)) x = 0).card = 0 := by omega
  have n30 : (univ.filter fun q => deg G (cl f (some q)) x = 3).card = 0 := by omega
  have all2 : ∀ t, deg G (cl f (some t)) x = 2 := by
    have n3' := n30
    rw [card_eq_zero, filter_eq_empty_iff] at n3'
    have le : ∀ t ∈ (univ : Finset ι), deg G (cl f (some t)) x ≤ 2 := fun t _ => by
      have h1 : deg G (cl f (some t)) x ≤ 3 := deg_le3 hf _ _
      have h2 := n3' (mem_univ t)
      omega
    have eq := (sum_eq_sum_iff_of_le le).1 (by
      rw [sum_const, card_univ, smul_eq_mul]; omega)
    exact fun t => eq t (mem_univ t)
  have relone : ∀ t, (rel x t).card = 1 := fun t => by
    have := tile_count (G := G) (cl f (some t)) (hf.1 _) x
    rw [all2 t, if_neg (by decide : ¬ (2:ℕ) = 0), if_neg (by decide : ¬ (2:ℕ) = 3)] at this
    show ((cl f (some t)).filter fun y => ∀ z ∈ cl f (some t), z ≠ y → G.Adj x z).card = 1
    omega
  have nbhigh : ∀ t, ∀ z ∈ cl f (some t), G.Adj x z → 2 * m ≤ deg G univ z := by
    intro t z hz hxz
    have full : univ.biUnion (rel x) = univ.filter fun v => ρ v < ρ x := by
      refine eq_of_subset_of_card_le (relcard x hx) ?_
      rw [hR.below, card_biUnion (disj x), sum_congr rfl fun t _ => relone t, sum_const,
        card_univ, smul_eq_mul, mul_one]
      omega
    have znot : ¬ ρ z < ρ x := by
      intro h
      have : z ∈ univ.biUnion (rel x) := by
        rw [full]; exact mem_filter.2 ⟨mem_univ _, h⟩
      obtain ⟨t', _, h'⟩ := mem_biUnion.1 this
      obtain ⟨hz', hadj⟩ := mem_filter.1 h'
      have tt : t' = t := by
        have a := mem_cl.1 hz
        rw [mem_cl.1 hz'] at a
        exact Option.some_injective _ a
      rw [tt] at hadj
      have : ∀ w ∈ cl f (some t), G.Adj x w := fun w hw => by
        by_cases h : w = z
        · exact h ▸ hxz
        · exact hadj w hw h
      have := deg_full this
      rw [all2 t, hf.1] at this
      omega
    have : z ≠ x := hxz.ne'
    have : ρ z ≠ ρ x := fun h => this (hR.inj h)
    exact hR.high z (by omega)
  -- name the two other uncovered vertices `p ∼ x`, `q ≁ x`
  obtain ⟨p, q, n1, n2, n3, hU, xp, xq, hp, hq⟩ : ∃ p q, x ≠ p ∧ x ≠ q ∧ p ≠ q ∧
      cl f none = {x, p, q} ∧ G.Adj x p ∧ ¬ G.Adj x q ∧ 2 * m ≤ deg G univ p
      ∧ 2 * m ≤ deg G univ q := by
    have e1' := e1
    rw [hU, deg_three n1 n2 n3] at e1'
    simp only [SimpleGraph.irrefl, if_false, zero_add] at e1'
    by_cases h : G.Adj x p
    · refine ⟨p, q, n1, n2, n3, hU, h, fun h' => ?_, hp, hq⟩
      simp [h, h'] at e1'
    · have h' : G.Adj x q := by
        by_contra h'
        simp [h, h'] at e1'
      refine ⟨q, p, n2, n1, n3.symm, ?_, h', h, hq, hp⟩
      rw [hU, pair_comm]
  have qU : deg G (cl f none) q ≤ 1 := by
    rw [hU, deg_three n1 n2 n3]
    have : ¬ G.Adj q x := fun h => xq h.symm
    simp [this]
    split_ifs <;> omega
  obtain ⟨t, ht⟩ : ∃ t, 3 ≤ deg G (cl f (some t)) q := by
    by_contra h
    push Not at h
    have : ∑ t, deg G (cl f (some t)) q ≤ ∑ _t : ι, 2 :=
      sum_le_sum fun t _ => by have := h t; omega
    rw [sum_const, card_univ, smul_eq_mul] at this
    have := deg_sum (G := G) f q
    omega
  have Nq := adj_of_deg3 hf ht
  obtain ⟨y, hyt, xy⟩ := exists_of_deg (G := G) (S := cl f (some t)) (v := x)
    (by rw [all2 t]; omega)
  have fq : f q = none := mem_cl.1 (hU ▸ by simp)
  have fy : f y = some t := mem_cl.1 hyt
  have hv : Valid G (sw f q y) := sw_valid hf fq fy fun z hz _ => Nq z hz
  have xny : x ≠ y := xy.ne
  have pny : p ≠ y := fun h => by
    have : f p = none := mem_cl.1 (hU ▸ by simp)
    rw [h, fy] at this
    exact absurd this (by simp)
  have hU' : cl (sw f q y) none = {x, p, y} := by
    rw [sw_none fq fy, hU]
    ext v
    simp only [mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro (h | ⟨h, h' | h' | h'⟩)
      exacts [Or.inr (Or.inr h), Or.inl h', Or.inr (Or.inl h'), absurd h' h]
    · rintro (h | h | h)
      · exact Or.inr ⟨h ▸ n2, Or.inl h⟩
      · exact Or.inr ⟨h ▸ n3, Or.inr (Or.inl h)⟩
      · exact Or.inl h
  have all' : ∀ t', 0 < deg G (cl (sw f q y) (some t')) x := by
    intro t'
    by_cases h : t' = t
    · obtain ⟨z, hz⟩ : (((cl f (some t)).filter (G.Adj x)).erase y).Nonempty := by
        refine card_pos.1 ?_
        have h1 := pred_card_le_card_erase (a := y) (s := (cl f (some t)).filter (G.Adj x))
        have h2 : ((cl f (some t)).filter (G.Adj x)).card = 2 := all2 t
        omega
      obtain ⟨zy, hz⟩ := mem_erase.1 hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      rw [h, sw_some fq fy]
      exact deg_pos (mem_insert_of_mem (mem_erase.2 ⟨zy, hz1⟩)) hz2
    · rw [sw_other fq fy t' h, all2 t']; omega
  have s := lemma31_sum hv hfac hU' n1 xny pny xp xy all'
  have := nbhigh t y hyt xy
  omega

end LiZhang
end CliqueFactors

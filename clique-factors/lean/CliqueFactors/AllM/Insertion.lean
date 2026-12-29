import CliqueFactors.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# The insertion lemma for any number of colours

Lemma 2.1 of `notes/M6-REDUCTION.md`. The high vertices are those of a set `H`, numbered by `ι`
with numbers in `[2, m]`, one number at least being unused. A high vertex numbered `j < m` has degree
at most `2b+1-j`, the one numbered `m` at most `b`, every other vertex at most `b-1`. Then a vertex
outside a proper `b`-colouring can be inserted, keeping the class sizes, by a chain of replacements.

The degree bounds are only asked of vertices satisfying `P`: the chain ends either with a free
class for the unplaced vertex or at a vertex failing `P`, and no vertex failing `P` is recoloured.
-/

namespace CliqueFactors.AllM

open Finset CliqueFactors
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W H : Finset α} {ι : α → ℕ} {P : α → Prop} {b m : ℕ}

/-- the degree bound of a vertex -/
def Small (F : SimpleGraph α) (W H : Finset α) (ι : α → ℕ) (b m : ℕ) (w : α) : Prop :=
  (w ∈ H → (ι w < m → deg F W w + ι w ≤ 2 * b + 1) ∧ (ι w = m → deg F W w ≤ b)) ∧
    (w ∉ H → deg F W w + 1 ≤ b)

/-- replacing the only neighbour of `w` in a class by `w` keeps the class sizes -/
theorem replace_card {c : α → ℕ} {w v : α} {t : ℕ} (hw : w ∈ W) (hv : v ∈ W) (hvw : v ≠ w)
    (hcv : c v = t) (i : ℕ) :
    (cls (W.erase v) (Function.update c w t) i).card = (cls (W.erase w) c i).card := by
  by_cases hi : i = t
  · have e : cls (W.erase v) (Function.update c w t) i =
        insert w ((cls (W.erase w) c i).erase v) := by
      ext x
      simp only [mem_insert, mem_erase, mem_cls]
      by_cases hx : x = w
      · subst hx
        simp [hvw.symm, hw, hi]
      · rw [Function.update_of_ne hx]
        simp only [hx, false_or, ne_eq, not_false_eq_true, true_and]
        tauto
    have vm : v ∈ cls (W.erase w) c i := mem_cls.2 ⟨mem_erase.2 ⟨hvw, hv⟩, hcv.trans hi.symm⟩
    have wn : w ∉ (cls (W.erase w) c i).erase v := fun h =>
      (mem_erase.1 (mem_cls.1 (mem_of_mem_erase h)).1).1 rfl
    rw [e, card_insert_of_notMem wn, card_erase_add_one vm]
  · congr 1
    ext x
    simp only [mem_erase, mem_cls]
    by_cases hx : x = w
    · subst hx
      rw [Function.update_self]
      constructor
      · rintro ⟨-, h⟩; exact absurd h.symm hi
      · rintro ⟨⟨h, -⟩, -⟩; exact absurd rfl h
    · rw [Function.update_of_ne hx]
      constructor
      · rintro ⟨⟨-, hxW⟩, h⟩; exact ⟨⟨hx, hxW⟩, h⟩
      · rintro ⟨⟨-, hxW⟩, h⟩
        exact ⟨⟨fun e => hi (by rw [← h, e, hcv]), hxW⟩, h⟩

/-- **Lemma 2.1.** From a proper colouring of `W - u` with `b` colours one reaches a proper
colouring of `W - w` with the same class sizes, where `w` either has a free colour or fails `P`. -/
theorem insertion (hm : m ≤ b + 2) (hH : ∀ h ∈ H, ι h ∈ Icc 2 m) (inj : Set.InjOn ι H)
    (gap : ∃ j ∈ Icc 2 m, ∀ h ∈ H, ι h ≠ j)
    (small : ∀ w ∈ W, P w → Small F W H ι b m w)
    {u : α} (hu : u ∈ W) (c : α → ℕ) (hb : ∀ v ∈ W.erase u, c v < b) (hc : Proper F (W.erase u) c) :
    ∃ w ∈ W, ∃ c' : α → ℕ, (∀ v ∈ W.erase w, c' v < b) ∧ Proper F (W.erase w) c' ∧
      (∀ i, (cls (W.erase w) c' i).card = (cls (W.erase u) c i).card) ∧
      (∀ v, v ≠ u → ¬ P v → c' v = c v) ∧
      (P w → ∃ t < b, ∀ v ∈ W.erase w, F.Adj w v → c' v ≠ t) := by
  -- induction on how far the number of the unplaced high vertex is from `m`
  suffices key : ∀ n w, w ∈ W → ∀ c' : α → ℕ, (∀ v ∈ W.erase w, c' v < b) →
      Proper F (W.erase w) c' → (∀ i, (cls (W.erase w) c' i).card = (cls (W.erase u) c i).card) →
      (∀ v, v ≠ u → ¬ P v → c' v = c v) → (w ∈ H → m < ι w + n) →
      ∃ w' ∈ W, ∃ c'' : α → ℕ, (∀ v ∈ W.erase w', c'' v < b) ∧ Proper F (W.erase w') c'' ∧
        (∀ i, (cls (W.erase w') c'' i).card = (cls (W.erase u) c i).card) ∧
        (∀ v, v ≠ u → ¬ P v → c'' v = c v) ∧
        (P w' → ∃ t < b, ∀ v ∈ W.erase w', F.Adj w' v → c'' v ≠ t) by
    exact key (m + 1) u hu c hb hc (fun _ => rfl) (fun _ _ _ => rfl) fun _ => by omega
  intro n
  induction n with
  | zero =>
    intro w hw c' h1 h2 h3 h4 h5
    refine ⟨w, hw, c', h1, h2, h3, h4, fun hP => ?_⟩
    by_cases hwH : w ∈ H
    · have := (mem_Icc.1 (hH w hwH)).2
      have := h5 hwH
      omega
    · -- a normal vertex has a free colour
      by_contra hfull
      push Not at hfull
      have d := (small w hw hP).2 hwH
      have : b ≤ deg F W w := by
        choose f hf ha hfc using hfull
        have : (range b).card ≤ (W.filter (F.Adj w)).card := by
          refine card_le_card_of_injOn (fun t => if h : t < b then f t h else w) (fun t ht => ?_)
            fun s hs t ht e => ?_
          · have ht := mem_range.1 ht
            simp only [dif_pos ht]
            exact mem_filter.2 ⟨mem_of_mem_erase (hf t ht), ha t ht⟩
          · have hs := mem_range.1 hs
            have ht := mem_range.1 ht
            simp only [dif_pos hs, dif_pos ht] at e
            rw [← hfc s hs, ← hfc t ht, e]
        rwa [card_range] at this
      omega
  | succ n ih =>
    intro w hw c' h1 h2 h3 h4 h5
    by_cases free : ∃ t < b, ∀ v ∈ W.erase w, F.Adj w v → c' v ≠ t
    · exact ⟨w, hw, c', h1, h2, h3, h4, fun _ => free⟩
    by_cases hP : P w
    swap
    · exact ⟨w, hw, c', h1, h2, h3, h4, fun h => absurd h hP⟩
    push Not at free
    set N : ℕ → Finset α := fun t => (W.erase w).filter fun v => F.Adj w v ∧ c' v = t with hN
    have Npos : ∀ t < b, 1 ≤ (N t).card := fun t ht => by
      obtain ⟨v, hv, ha, hcv⟩ := free t ht
      exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, ha, hcv⟩⟩
    have Nsum : ∑ t ∈ range b, (N t).card ≤ deg F W w := by
      have dis : (range b : Set ℕ).PairwiseDisjoint N := fun s _ t _ hst =>
        disjoint_left.2 fun v hs ht =>
          hst ((mem_filter.1 hs).2.2.symm.trans (mem_filter.1 ht).2.2)
      rw [← card_biUnion dis]
      refine card_le_card fun v hv => ?_
      obtain ⟨t, _, hv⟩ := mem_biUnion.1 hv
      obtain ⟨hv, ha, _⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨mem_of_mem_erase hv, ha⟩
    have normal_w : w ∈ H := by
      by_contra hwH
      have := (small w hw hP).2 hwH
      have : b ≤ deg F W w := by
        refine le_trans ?_ Nsum
        have := sum_le_sum fun t (ht : t ∈ range b) => Npos t (mem_range.1 ht)
        simpa using this
      omega
    -- replacing the only neighbour of `w` in class `t`
    have step : ∀ t < b, ∀ v, N t = {v} → (v ∈ H → m < ι v + n) →
        ∃ w' ∈ W, ∃ c'' : α → ℕ, (∀ v ∈ W.erase w', c'' v < b) ∧ Proper F (W.erase w') c'' ∧
          (∀ i, (cls (W.erase w') c'' i).card = (cls (W.erase u) c i).card) ∧
          (∀ v, v ≠ u → ¬ P v → c'' v = c v) ∧
          (P w' → ∃ t < b, ∀ v ∈ W.erase w', F.Adj w' v → c'' v ≠ t) := by
      intro t ht v hv hn
      have vN : v ∈ N t := hv ▸ mem_singleton_self v
      obtain ⟨ve, ha, hcv⟩ := mem_filter.1 vN
      obtain ⟨vw, vW⟩ := mem_erase.1 ve
      have old : ∀ x, x ∈ W.erase v → x ≠ w → x ∈ W.erase w := fun x hx hxw =>
        mem_erase.2 ⟨hxw, mem_of_mem_erase hx⟩
      refine ih v vW (Function.update c' w t) ?_ ?_ ?_ ?_ hn
      · intro x hx
        by_cases hxw : x = w
        · rw [hxw, Function.update_self]; exact ht
        · rw [Function.update_of_ne hxw]; exact h1 x (old x hx hxw)
      · have key : ∀ y ∈ W.erase v, y ≠ w → F.Adj w y → c' y ≠ t := fun y hy hyw hwy e => by
          have : y ∈ N t := mem_filter.2 ⟨old y hy hyw, hwy, e⟩
          rw [hv, mem_singleton] at this
          exact (mem_erase.1 hy).1 this
        intro x hx y hy hxy
        by_cases hxw : x = w
        · by_cases hyw : y = w
          · exact absurd (hxw.trans hyw.symm) hxy.ne
          rw [hxw, Function.update_self, Function.update_of_ne hyw]
          exact (key y hy hyw (hxw ▸ hxy)).symm
        by_cases hyw : y = w
        · rw [hyw, Function.update_self, Function.update_of_ne hxw]
          exact key x hx hxw (hyw ▸ hxy.symm)
        rw [Function.update_of_ne hxw, Function.update_of_ne hyw]
        exact h2 x (old x hx hxw) y (old y hy hyw) hxy
      · intro i
        rw [replace_card hw vW vw hcv i]
        exact h3 i
      · intro x hxu hxP
        rw [Function.update_of_ne (fun e : x = w => hxP (e ▸ hP))]
        exact h4 x hxu hxP
    by_cases easy : ∃ t < b, ∃ v, N t = {v} ∧ v ∉ H
    · obtain ⟨t, ht, v, hv, hvH⟩ := easy
      exact step t ht v hv fun h => absurd h hvH
    -- all classes with one neighbour have a high one
    set T := (range b).filter fun t => (N t).card = 1 with hT
    have count : 2 * b ≤ deg F W w + T.card := by
      have a : ∑ t ∈ range b, 2 ≤ ∑ t ∈ range b, ((N t).card + if (N t).card = 1 then 1 else 0) :=
        sum_le_sum fun t ht => by
          have := Npos t (mem_range.1 ht)
          split_ifs <;> omega
      rw [sum_add_distrib, sum_boole, Nat.cast_id, ← hT, sum_const, card_range, smul_eq_mul] at a
      omega
    have one : ∀ t ∈ T, ∃ v, N t = {v} ∧ v ∈ H ∧ v ∈ W ∧ v ≠ w ∧ c' v = t := by
      intro t ht
      obtain ⟨htb, h1t⟩ := mem_filter.1 ht
      obtain ⟨v, hv⟩ := card_eq_one.1 h1t
      have vN : v ∈ N t := hv ▸ mem_singleton_self v
      obtain ⟨ve, _, hcv⟩ := mem_filter.1 vN
      obtain ⟨vw, vW⟩ := mem_erase.1 ve
      refine ⟨v, hv, ?_, vW, vw, hcv⟩
      by_contra hvH
      exact easy ⟨t, mem_range.1 htb, v, hv, hvH⟩
    haveI : Nonempty α := ⟨w⟩
    choose! g hg gH gW gw gc using one
    have ginj : Set.InjOn (fun t => ι (g t)) T := fun s hs t ht e => by
      have e' : g s = g t := inj (gH s hs) (gH t ht) e
      rw [← gc s hs, ← gc t ht, e']
    have wj := mem_Icc.1 (hH w normal_w)
    have gne : ∀ t ∈ T, ι (g t) ≠ ι w := fun t ht e => gw t ht (inj (gH t ht) normal_w e)
    have dw := (small w hw hP).1 normal_w
    obtain ⟨t, htT, hbig⟩ : ∃ t ∈ T, ι w < ι (g t) := by
      by_contra none
      push Not at none
      rcases lt_or_eq_of_le wj.2 with hlt | heq
      · have := dw.1 hlt
        have : T.card ≤ (Ico 2 (ι w)).card :=
          card_le_card_of_injOn _ (fun t ht => mem_Ico.2
            ⟨(mem_Icc.1 (hH _ (gH t ht))).1, lt_of_le_of_ne (none t ht) (gne t ht)⟩) ginj
        rw [Nat.card_Ico] at this
        omega
      · have := dw.2 heq
        obtain ⟨j, hj, gj⟩ := gap
        have hj' := mem_Icc.1 hj
        have jm : j ≠ m := fun e => gj w normal_w (heq.trans e.symm)
        have : T.card ≤ ((Ico 2 m).erase j).card :=
          card_le_card_of_injOn _ (fun t ht => by
            have a := mem_Icc.1 (hH _ (gH t ht))
            have b' := gne t ht
            exact mem_erase.2 ⟨gj _ (gH t ht), mem_Ico.2 ⟨a.1, by omega⟩⟩) ginj
        rw [card_erase_of_mem (mem_Ico.2 ⟨hj'.1, lt_of_le_of_ne hj'.2 jm⟩), Nat.card_Ico] at this
        have := hj'.1
        omega
    refine step t (mem_range.1 (mem_filter.1 htT).1) (g t) (hg t htT) fun _ => ?_
    have := h5 normal_w
    omega

end CliqueFactors.AllM

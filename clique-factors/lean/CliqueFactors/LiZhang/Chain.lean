import CliqueFactors.LiZhang.Path

/-!
# Lemma 4.1 and the exchange chain (Corollary 4.2, Lemma 4.3, Proposition 4.4)
-/

namespace CliqueFactors
namespace LiZhang

open Finset
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι} {m : ℕ} {ρ : V → ℕ}

/-- the data of Lemma 4.1: the uncovered set `{x, p, q}` and the protected triangle `C` -/
structure State (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) (C : ι) (p q : V)
    (f : V → Option ι) (x : V) : Prop where
  valid : Valid G f
  hU : cl f none = {x, p, q}
  xp : x ≠ p
  xq : x ≠ q
  pq : p ≠ q
  low : deg G univ x < 2 * m
  hp : 2 * m ≤ deg G univ p
  hq : 2 * m ≤ deg G univ q
  hi : ∃ h ∈ cl f (some C), 2 * m ≤ deg G univ h
  two : 2 ≤ ((cl f (some C)).filter fun v => ρ v < ρ x).card

variable {C : ι} {p q x y : V}

theorem rank_lt_of_low (hR : Ranked G m ρ) (hx : deg G univ x < 2 * m)
    (hp : 2 * m ≤ deg G univ p) : ρ x < ρ p := by
  rcases lt_trichotomy (ρ x) (ρ p) with h | h | h
  · exact h
  · have := hR.inj h; rw [this] at hx; omega
  · have := hR.mono p x h; omega

theorem rank_low (hR : Ranked G m ρ) (hx : deg G univ x < 2 * m) : ρ x < m := by
  by_contra h
  have := hR.high x (by omega)
  omega

set_option maxHeartbeats 1000000 in
theorem lemma41 (hR : Ranked G m ρ) (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : State G m ρ C p q f x) :
    ∃ Q, Q ≠ C ∧ 1 + ((cl f (some Q)).filter fun v => ρ v < ρ x).card
      < deg G (cl f (some Q)) x := by
  have hf := h.valid
  by_contra hcon
  push Not at hcon
  set cx : ι → ℕ := fun Q => ((cl f (some Q)).filter fun v => ρ v < ρ x).card with hcx
  change ∀ Q, Q ≠ C → deg G (cl f (some Q)) x ≤ 1 + cx Q at hcon
  have fx : f x = none := mem_cl.1 (h.hU ▸ by simp)
  have xm := rank_low hR h.low
  have rp := rank_lt_of_low hR h.low h.hp
  have rq := rank_lt_of_low hR h.low h.hq
  have three : ∀ Q (v : V), deg G (cl f (some Q)) v ≤ 3 := fun Q v => deg_le3 hf _ _
  -- the protected triangle has exactly two vertices below `x`
  have cC : cx C = 2 := by
    obtain ⟨w, hw, Hw⟩ := h.hi
    have : (cl f (some C)).filter (fun v => ρ v < ρ x) ⊆ (cl f (some C)).erase w := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      refine mem_erase.2 ⟨fun e => ?_, hv1⟩
      have := rank_lt_of_low hR h.low Hw
      rw [e] at hv2; omega
    have := card_le_card this
    rw [card_erase_of_mem hw, hf.1] at this
    have := h.two
    simp only [hcx]
    omega
  have below : ρ x = ∑ Q, cx Q := by
    have := card_eq_sum_card_fiberwise (s := univ.filter fun v => ρ v < ρ x) (t := univ)
      (f := f) fun _ _ => mem_univ _
    rw [Fintype.sum_option, hR.below] at this
    have e : ∀ c, ((univ.filter fun v => ρ v < ρ x).filter fun v => f v = c)
        = (cl f c).filter fun v => ρ v < ρ x := by
      intro c; ext v; simp only [mem_filter, mem_univ, true_and, mem_cl, and_comm]
    simp only [e] at this
    have z : (cl f none).filter (fun v => ρ v < ρ x) = ∅ := by
      refine filter_false_of_mem fun v hv => ?_
      rw [h.hU] at hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with e | e | e <;> rw [e] <;> omega
    rw [z, card_empty, zero_add] at this
    exact this
  set a := deg G (cl f none) x with ha
  set j := deg G (cl f (some C)) x with hj
  have a_eq : a = (if G.Adj x p then 1 else 0) + (if G.Adj x q then 1 else 0) := by
    rw [ha, h.hU, deg_three h.xp h.xq h.pq]; simp
  have a2 : a ≤ 2 := by rw [a_eq]; split_ifs <;> omega
  have j3 : j ≤ 3 := three _ _
  set R := univ.erase C with hRs
  have mR : ∀ Q ∈ R, deg G (cl f (some Q)) x ≤ 1 + cx Q :=
    fun Q hQ => hcon Q (mem_erase.1 hQ).1
  set s := ∑ Q ∈ R, (1 + cx Q - deg G (cl f (some Q)) x) with hs
  have Rc : R.card + 2 = m := by
    rw [hRs, card_erase_of_mem (mem_univ _), card_univ]
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨C⟩
    omega
  have sumR : (∑ Q ∈ R, deg G (cl f (some Q)) x) + s = R.card + ∑ Q ∈ R, cx Q := by
    rw [hs, ← sum_add_distrib]
    have : ∀ Q ∈ R, deg G (cl f (some Q)) x + (1 + cx Q - deg G (cl f (some Q)) x)
        = 1 + cx Q := fun Q hQ => by have := mR Q hQ; omega
    rw [sum_congr rfl this, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have cR : (∑ Q ∈ R, cx Q) + cx C = ρ x := by
    rw [below]; exact sum_erase_add _ _ (mem_univ C)
  have bx : deg G univ x = a + j + ∑ Q ∈ R, deg G (cl f (some Q)) x := by
    rw [deg_sum f x, ← sum_erase_add _ _ (mem_univ C), ← hRs, ← ha, ← hj]; omega
  -- the degree identity (4.2)
  have id : deg G univ x + s + 4 = a + j + m + ρ x := by omega
  have r2 : 2 ≤ ρ x := by omega
  have hsQ : ∀ Q ∈ R, 1 + cx Q - deg G (cl f (some Q)) x ≤ s := fun Q hQ =>
    single_le_sum (f := fun Q => 1 + cx Q - deg G (cl f (some Q)) x) (fun _ _ => Nat.zero_le _) hQ
  have Cpos : ∀ Q, 0 < deg G (cl f (some Q)) x → True := fun _ _ => trivial
  have xpq : G.Adj x p → G.Adj x q → (∀ Q, 0 < deg G (cl f (some Q)) x) → False := by
    intro e1 e2 all
    have := lemma31_sum hf hfac h.hU h.xp h.xq h.pq e1 e2 all
    have := h.hp
    have := h.hq
    omega
  have a2adj : a = 2 → G.Adj x p ∧ G.Adj x q := by
    intro e
    rw [a_eq] at e
    refine ⟨?_, ?_⟩ <;> by_contra c <;> rw [if_neg c] at e <;> split_ifs at e <;> omega
  rcases Nat.lt_or_ge (ρ x + 1) m with k | k
  · have := hR.low x k
    have sz : s = 0 := by omega
    obtain ⟨e1, e2⟩ := a2adj (by omega)
    refine xpq e1 e2 fun Q => ?_
    by_cases hQ : Q = C
    · rw [hQ, ← hj]; omega
    · have := hsQ Q (mem_erase.2 ⟨hQ, mem_univ _⟩)
      have := mR Q (mem_erase.2 ⟨hQ, mem_univ _⟩)
      omega
  have km : ρ x + 1 = m := by omega
  have dx : deg G univ x + 1 = 2 * m := by
    have := hR.mid x (by omega); have := h.low; omega
  have a1le : 1 ≤ a := by omega
  -- below `x` are exactly the other low vertices
  have lowdeg : ∀ v, v ≠ x → deg G univ v < 2 * m → ρ v < ρ x := by
    intro v vx hv
    have := rank_low hR hv
    have : ρ v ≠ ρ x := fun e => vx (hR.inj e)
    omega
  have highc : ∀ v, deg G univ v < 2 * m → v ∈ cl f (some C) ∨ True := fun _ _ => Or.inr trivial
  have rank_of_high : ∀ v, ¬ ρ v < ρ x → v ≠ x → 2 * m ≤ deg G univ v := by
    intro v h1 h2
    by_contra c
    exact h1 (lowdeg v h2 (by omega))
  have fnx : ∀ Q, ∀ v ∈ cl f (some Q), v ≠ x := by
    intro Q v hv e
    rw [mem_cl, e, fx] at hv
    exact absurd hv (by simp)
  rcases (show a = 2 ∨ a = 1 by omega) with a_two | a_one
  · obtain ⟨e1, e2⟩ := a2adj a_two
    by_cases all : ∀ Q, 0 < deg G (cl f (some Q)) x
    · exact xpq e1 e2 all
    push Not at all
    obtain ⟨Q, hQ⟩ := all
    have QC : Q ≠ C := fun e => by rw [e, ← hj] at hQ; omega
    have QR : Q ∈ R := mem_erase.2 ⟨QC, mem_univ _⟩
    have := hsQ Q QR
    have s1 : s = 1 := by omega
    have c0 : cx Q = 0 := by omega
    have others : ∀ Q', Q' ≠ Q → 0 < deg G (cl f (some Q')) x := by
      intro Q' hQ'
      by_cases e : Q' = C
      · rw [e, ← hj]; omega
      have QR' : Q' ∈ R := mem_erase.2 ⟨e, mem_univ _⟩
      have two := sum_le_sum_of_subset (f := fun Q => 1 + cx Q - deg G (cl f (some Q)) x)
        (show ({Q', Q} : Finset ι) ⊆ R by
          intro z hz
          rcases mem_insert.1 hz with hz | hz
          · rw [hz]; exact QR'
          · rw [mem_singleton.1 hz]; exact QR)
      rw [sum_pair hQ', ← hs] at two
      have := mR Q' QR'
      omega
    have low := lemma32 hf hfac hm h.hU h.xp h.xq h.pq e1 e2 h.hp h.hq (by omega) Q
      (by omega) others
    obtain ⟨y, hy⟩ := card_pos.1 (by rw [hf.1]; omega : 0 < (cl f (some Q)).card)
    have := lowdeg y (fnx Q y hy) (low y hy)
    have : y ∈ (cl f (some Q)).filter fun v => ρ v < ρ x := mem_filter.2 ⟨hy, this⟩
    rw [card_eq_zero.1 c0] at this
    exact absurd this (notMem_empty _)
  have j_three : j = 3 := by omega
  have s0 : s = 0 := by omega
  have deq : ∀ Q, Q ≠ C → deg G (cl f (some Q)) x = 1 + cx Q := by
    intro Q hQ
    have := hsQ Q (mem_erase.2 ⟨hQ, mem_univ _⟩)
    have := mR Q (mem_erase.2 ⟨hQ, mem_univ _⟩)
    omega
  have allpos : ∀ Q, 0 < deg G (cl f (some Q)) x := by
    intro Q
    by_cases hQ : Q = C
    · rw [hQ, ← hj]; omega
    · rw [deq Q hQ]; omega
  -- name the uncovered high vertices so that `x ∼ p'`, `x ≁ q'`
  obtain ⟨p', q', hU', n1, n2, n3, e1, e2, Hp, Hq⟩ : ∃ p' q', cl f none = {x, p', q'} ∧ x ≠ p'
      ∧ x ≠ q' ∧ p' ≠ q' ∧ G.Adj x p' ∧ ¬ G.Adj x q' ∧ 2 * m ≤ deg G univ p'
      ∧ 2 * m ≤ deg G univ q' := by
    rw [a_eq] at a_one
    by_cases c : G.Adj x p
    · refine ⟨p, q, h.hU, h.xp, h.xq, h.pq, c, fun c' => ?_, h.hp, h.hq⟩
      simp [c, c'] at a_one
    · have c' : G.Adj x q := by
        by_contra c'
        simp [c, c'] at a_one
      exact ⟨q, p, by rw [h.hU, pair_comm], h.xq, h.xp, h.pq.symm, c', c, h.hq, h.hp⟩
  have fq' : f q' = none := mem_cl.1 (hU' ▸ by simp)
  -- `q'` sees a whole triangle
  obtain ⟨Q, hQ3⟩ : ∃ Q, 3 ≤ deg G (cl f (some Q)) q' := by
    by_contra c
    push Not at c
    have le : ∑ Q, deg G (cl f (some Q)) q' ≤ ∑ _Q : ι, 2 :=
      sum_le_sum fun Q _ => by have := c Q; omega
    rw [sum_const, card_univ, smul_eq_mul] at le
    have q1 : deg G (cl f none) q' ≤ 1 := by
      have : ¬ G.Adj q' x := fun c => e2 c.symm
      rw [hU', deg_three n1 n2 n3]; simp [this]; split_ifs <;> omega
    have := deg_sum (G := G) f q'
    omega
  have Nq := adj_of_deg3 hf hQ3
  -- a high neighbour of `x` in it
  obtain ⟨y, hy, xy, Hy⟩ : ∃ y ∈ cl f (some Q), G.Adj x y ∧ 2 * m ≤ deg G univ y := by
    by_cases QC : Q = C
    · obtain ⟨w, hw, Hw⟩ := h.hi
      rw [QC]
      exact ⟨w, hw, adj_of_deg3 hf (c := some C) (v := x) (by omega) w hw, Hw⟩
    · by_contra c
      have : (cl f (some Q)).filter (G.Adj x) ⊆ (cl f (some Q)).filter fun v => ρ v < ρ x := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨hv1, lowdeg v (fnx Q v hv1) ?_⟩
        by_contra c'
        exact c ⟨v, hv1, hv2, by omega⟩
      have le := card_le_card this
      change deg G (cl f (some Q)) x ≤ cx Q at le
      rw [deq Q QC] at le
      omega
  have fy : f y = some Q := mem_cl.1 hy
  have hv : Valid G (sw f q' y) := sw_valid hf fq' fy fun z hz _ => Nq z hz
  have U' : cl (sw f q' y) none = {x, p', y} := by
    have hU2 : cl f none = {q', x, p'} := by
      rw [hU']; ext v; simp only [mem_insert, mem_singleton]; tauto
    exact sw_U hU2 n2.symm n3.symm fy
  have xny : x ≠ y := xy.ne
  have pny : p' ≠ y := ne_of_U hU' (by simp) fy
  by_cases c : 0 < deg G (cl (sw f q' y) (some Q)) x
  · have all' : ∀ Q', 0 < deg G (cl (sw f q' y) (some Q')) x := by
      intro Q'
      by_cases e : Q' = Q
      · rw [e]; exact c
      · rw [sw_other fq' fy Q' e]; exact allpos Q'
    have := lemma31_sum hv hfac U' n1 xny pny e1 xy all'
    omega
  have c0 : deg G (cl (sw f q' y) (some Q)) x = 0 := by omega
  rw [deg_eq_zero] at c0
  have onlyy : ∀ z ∈ cl f (some Q), z ≠ y → ¬ G.Adj x z := by
    intro z hz zy
    exact c0 z (by rw [sw_some fq' fy]; exact mem_insert_of_mem (mem_erase.2 ⟨zy, hz⟩))
  have d1 : deg G (cl f (some Q)) x ≤ 1 := by
    have : (cl f (some Q)).filter (G.Adj x) ⊆ {y} := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      rw [mem_singleton]
      by_contra zy
      exact onlyy z hz1 zy hz2
    exact card_le_card this
  have QC : Q ≠ C := fun e => by rw [e, ← hj] at d1; omega
  have cQ : cx Q = 0 := by have := deq Q QC; omega
  have Qhigh : ∀ v ∈ cl f (some Q), 2 * m ≤ deg G univ v := by
    intro v hv'
    refine rank_of_high v (fun c => ?_) (fnx Q v hv')
    have : v ∈ (cl f (some Q)).filter fun v => ρ v < ρ x := mem_filter.2 ⟨hv', c⟩
    rw [card_eq_zero.1 cQ] at this
    exact absurd this (notMem_empty _)
  have others : ∀ Q', Q' ≠ Q → 0 < deg G (cl (sw f q' y) (some Q')) x := by
    intro Q' e
    rw [sw_other fq' fy Q' e]; exact allpos Q'
  have low := lemma32 hv hfac hm U' n1 xny pny e1 xy Hp Hy (by omega) Q
    (deg_eq_zero.2 c0) others q' (by rw [sw_some fq' fy]; exact mem_insert_self _ _)
  omega

/-! ## The chain -/

/-- the exchange releasing `y` from the triangle `Q`, with `x` inserted -/
theorem State.next {Q : ι} (h : State G m ρ C p q f x) (QC : Q ≠ C) (hy : y ∈ cl f (some Q))
    (hadj : ∀ z ∈ cl f (some Q), z ≠ y → G.Adj x z) (lt : ρ x < ρ y)
    (ly : deg G univ y < 2 * m) : State G m ρ C p q (sw f x y) y := by
  have fx : f x = none := mem_cl.1 (h.hU ▸ by simp)
  have fy : f y = some Q := mem_cl.1 hy
  have U' : cl (sw f x y) none = {p, q, y} := sw_U h.hU h.xp h.xq fy
  have eC : cl (sw f x y) (some C) = cl f (some C) := sw_other fx fy C QC.symm
  refine ⟨sw_valid h.valid fx fy hadj, ?_, ?_, ?_, h.pq, ly, h.hp, h.hq, by rw [eC]; exact h.hi, ?_⟩
  · rw [U']; ext v; simp only [mem_insert, mem_singleton]; tauto
  · exact (ne_of_U h.hU (a := p) (by simp) fy).symm
  · exact (ne_of_U h.hU (a := q) (by simp) fy).symm
  · rw [eC]
    refine h.two.trans (card_le_card fun v hv => ?_)
    rw [mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.trans lt⟩

/-- Corollary 4.2, Lemma 4.3 and Proposition 4.4 in one induction on the rank -/
theorem chain (hR : Ranked G m ρ) (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    {t s : ℕ} (min_t : ∀ g : V → Option ι, ∀ s', Good G m ρ (lowT G m g).card s' g →
      t ≤ (lowT G m g).card)
    (max_s : ∀ g : V → Option ι, Good G m ρ t (psi G m ρ g) g → psi G m ρ g ≤ s) :
    ∀ n (f : V → Option ι) (x : V), Fintype.card V - ρ x = n → State G m ρ C p q f x →
      (lowT G m f).card + 1 = t → s ≤ psi G m ρ f + ρ x →
      ∀ Q, Q ≠ C → ∀ y ∈ cl f (some Q), (∀ z ∈ cl f (some Q), z ≠ y → G.Adj x z) → ρ x < ρ y →
        psi G m ρ f + ρ x ≤ s ∧ ∀ z ∈ cl f (some Q), z ≠ y → ρ z < ρ x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f x hn h ht hs Q QC y hy hadj lt
    have fx : f x = none := mem_cl.1 (h.hU ▸ by simp)
    have fy : f y = some Q := mem_cl.1 hy
    have hv := sw_valid h.valid fx fy hadj
    have eQ := sw_some (x := x) (y := y) (q := Q) (f := f) fx fy
    set S := (cl f (some Q)).erase y with hS
    set β := S.sup ρ with hβ
    have yS : y ∉ S := notMem_erase _ _
    have eOld : cl f (some Q) = insert y S := (insert_erase hy).symm
    have supOld : (cl f (some Q)).sup ρ = max (ρ y) β := by rw [eOld, sup_insert]
    have supNew : (cl (sw f x y) (some Q)).sup ρ = max (ρ x) β := by rw [eQ, sup_insert]
    have other : ∀ Q', Q' ≠ Q → cl (sw f x y) (some Q') = cl f (some Q') := sw_other fx fy
    have memOther : ∀ Q', Q' ≠ Q → (Q' ∈ lowT G m (sw f x y) ↔ Q' ∈ lowT G m f) := by
      intro Q' e
      rw [mem_lowT, mem_lowT, other Q' e]
    have eraseEq : (lowT G m (sw f x y)).erase Q = (lowT G m f).erase Q := by
      ext Q'
      rw [mem_erase, mem_erase]
      exact and_congr_right fun e => memOther Q' e
    have sumEq : ∑ Q' ∈ (lowT G m f).erase Q, (cl (sw f x y) (some Q')).sup ρ
        = ∑ Q' ∈ (lowT G m f).erase Q, (cl f (some Q')).sup ρ :=
      sum_congr rfl fun Q' e => by rw [other Q' (mem_erase.1 e).1]
    -- conclusion from `β ≤ ρ x`
    have fin : β ≤ ρ x → ∀ z ∈ cl f (some Q), z ≠ y → ρ z < ρ x := by
      intro hb z hz zy
      have : ρ z ≤ β := le_sup (mem_erase.2 ⟨zy, hz⟩)
      have : ρ z ≠ ρ x := fun e => by
        have := hR.inj e
        rw [this, mem_cl, fx] at hz
        exact absurd hz (by simp)
      omega
    have newlow : (Q ∈ lowT G m (sw f x y)) ↔ ∀ z ∈ S, deg G univ z < 2 * m := by
      rw [mem_lowT, eQ, forall_mem_insert]
      exact and_iff_right h.low
    by_cases Hy : 2 * m ≤ deg G univ y
    · -- the chain ends
      have Qold : Q ∉ lowT G m f := fun c => by
        have := mem_lowT.1 c y hy; omega
      have U' : cl (sw f x y) none = {p, q, y} := sw_U h.hU h.xp h.xq fy
      have high' : ∀ u ∈ cl (sw f x y) none, 2 * m ≤ deg G univ u := by
        rw [U']
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with e | e | e <;> rw [e]
        exacts [h.hp, h.hq, Hy]
      have ge := min_t _ (psi G m ρ (sw f x y)) ⟨hv, high', rfl, rfl⟩
      have base : (lowT G m f).erase Q = lowT G m f := erase_eq_of_notMem Qold
      have Qnew : Q ∈ lowT G m (sw f x y) := by
        by_contra c
        rw [erase_eq_of_notMem c, base] at eraseEq
        rw [eraseEq] at ge
        omega
      have e1 : lowT G m (sw f x y) = insert Q (lowT G m f) := by
        rw [← insert_erase Qnew, eraseEq, base]
      have card' : (lowT G m (sw f x y)).card = t := by
        rw [e1, card_insert_of_notMem Qold, ht]
      have psi' : psi G m ρ (sw f x y) = max (ρ x) β + psi G m ρ f := by
        unfold psi
        rw [e1, sum_insert Qold, supNew]
        rw [base] at sumEq
        rw [sumEq]
      have le := max_s _ ⟨hv, high', card', rfl⟩
      rw [psi'] at le
      exact ⟨by omega, fin (by omega)⟩
    · have ly : deg G univ y < 2 * m := by omega
      have h' := h.next QC hy hadj lt ly
      -- the new state satisfies the same invariant
      have inv : (lowT G m (sw f x y)).card + 1 = t ∧
          ((Q ∈ lowT G m f ∧ psi G m ρ (sw f x y) + ρ y + max (ρ y) β
              = psi G m ρ f + ρ y + max (ρ x) β) ∨
           (Q ∉ lowT G m f ∧ psi G m ρ (sw f x y) = psi G m ρ f)) := by
        have iff : Q ∈ lowT G m (sw f x y) ↔ Q ∈ lowT G m f := by
          rw [newlow, mem_lowT, eOld, forall_mem_insert]
          exact (and_iff_right ly).symm
        have same : lowT G m (sw f x y) = lowT G m f := by
          ext Q'
          by_cases e : Q' = Q
          · rw [e]; exact iff
          · exact memOther Q' e
        refine ⟨by rw [same]; exact ht, ?_⟩
        by_cases c : Q ∈ lowT G m f
        · refine Or.inl ⟨c, ?_⟩
          have a := sum_erase_add _ (fun Q' => (cl (sw f x y) (some Q')).sup ρ) c
          have b := sum_erase_add _ (fun Q' => (cl f (some Q')).sup ρ) c
          unfold psi
          rw [same]
          rw [sumEq, supNew] at a
          rw [supOld] at b
          omega
        · refine Or.inr ⟨c, ?_⟩
          unfold psi
          rw [same]
          exact sum_congr rfl fun Q' e => by
            rw [other Q' fun c' => c (c' ▸ e)]
      obtain ⟨ht', cases⟩ := inv
      have mono : psi G m ρ f + ρ x ≤ psi G m ρ (sw f x y) + ρ y := by
        rcases cases with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
      -- a further exchange, by Lemma 4.1
      obtain ⟨Q1, Q1C, big⟩ := lemma41 hR hm hfac h'
      obtain ⟨y1, hy1, hadj1⟩ := deg_ge_two (G := G) (v := y) (h'.valid.1 (some Q1))
        (show 2 ≤ deg G (cl (sw f x y) (some Q1)) y by omega)
      obtain ⟨y2, hy2, hadj2, lt2⟩ : ∃ y2 ∈ cl (sw f x y) (some Q1),
          (∀ z ∈ cl (sw f x y) (some Q1), z ≠ y2 → G.Adj y z) ∧ ρ y < ρ y2 := by
        have fyn : sw f x y y = none := mem_cl.1 (h'.hU ▸ by simp)
        have ge : ∀ v ∈ cl (sw f x y) (some Q1), ¬ ρ v < ρ y → ρ y < ρ v := by
          intro v hv' c
          have : ρ v ≠ ρ y := fun e => by
            have := hR.inj e
            rw [this, mem_cl, fyn] at hv'
            exact absurd hv' (by simp)
          omega
        have card3 := h'.valid.1 (some Q1)
        have split := card_filter_add_card_filter_not (s := cl (sw f x y) (some Q1))
          (fun v => ρ v < ρ y)
        have d3 : deg G (cl (sw f x y) (some Q1)) y ≤ 3 := deg_le3 h'.valid _ _
        by_cases d : 3 ≤ deg G (cl (sw f x y) (some Q1)) y
        · have N := adj_of_deg3 h'.valid d
          obtain ⟨v, hv'⟩ := card_pos.1 (show 0 <
            ((cl (sw f x y) (some Q1)).filter fun v => ¬ ρ v < ρ y).card by omega)
          obtain ⟨v1, v2⟩ := mem_filter.1 hv'
          exact ⟨v, v1, fun z hz _ => N z hz, ge v v1 v2⟩
        · refine ⟨y1, hy1, hadj1, ge y1 hy1 ?_⟩
          have : ((cl (sw f x y) (some Q1)).filter fun v => ρ v < ρ y) = ∅ :=
            card_eq_zero.1 (by omega)
          intro c
          have : y1 ∈ (cl (sw f x y) (some Q1)).filter fun v => ρ v < ρ y :=
            mem_filter.2 ⟨hy1, c⟩
          simp [‹((cl (sw f x y) (some Q1)).filter fun v => ρ v < ρ y) = ∅›] at this
      have lc := hR.lt_card y
      have := (ih (Fintype.card V - ρ y) (by omega) (sw f x y) y rfl h' ht' (by omega)
        Q1 Q1C y2 hy2 hadj2 lt2).1
      rcases cases with ⟨_, e⟩ | ⟨_, e⟩
      · refine ⟨by omega, fin ?_⟩
        have : β ≠ ρ y := fun c => by
          have : β ≤ ρ y := c.le
          rcases S.eq_empty_or_nonempty with em | ne
          · rw [hβ, em, sup_empty] at c
            have : ρ y = 0 := c.symm
            omega
          · obtain ⟨w, hw, ew⟩ := exists_mem_eq_sup S ne ρ
            rw [← hβ, c] at ew
            exact yS (by rw [hR.inj ew]; exact hw)
        omega
      · omega

end LiZhang
end CliqueFactors

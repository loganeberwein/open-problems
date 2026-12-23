import CliqueFactors.LiZhang.Base

/-!
# The local lemmas of Li and Zhang (Lemmas 3.1 and 3.2, undirected)
-/

namespace CliqueFactors
namespace LiZhang

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι}

theorem deg_uncovered_le {a c b : V} (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3)
    (hU : cl f none = {c, a, b}) (hca : G.Adj c a) (hcb : G.Adj c b) :
    deg G (cl f none) a ≤ 1 ∧ deg G (cl f none) b ≤ 1 := by
  have ncl : ¬ G.Adj a b := fun hab => by
    have h := isC_triple hca hcb hab
    rw [← hU] at h
    refine hfac (factor_of f hf.1 fun c' => ?_)
    match c' with
    | none => exact h
    | some q => exact hf.2 q
  have h3 := hf.1 none
  rw [hU] at h3 ⊢
  have nca : c ≠ a := hca.ne
  have ncb : c ≠ b := hcb.ne
  have nab : a ≠ b := by
    intro h
    rw [h] at h3
    have : ({c, b, b} : Finset V) = {c, b} := by simp
    rw [this, card_pair ncb] at h3
    omega
  rw [deg_three nca ncb nab, deg_three nca ncb nab]
  have ncl' : ¬ G.Adj b a := fun h => ncl h.symm
  simp [hca.symm, hcb.symm, ncl, ncl']

/-- Lemma 3.1, one triangle -/
theorem lemma31 (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {c a1 a2 : V}
    (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1) (n2 : c ≠ a2) (n3 : a1 ≠ a2)
    (h1 : G.Adj c a1) (h2 : G.Adj c a2) (q : ι) (hc : 0 < deg G (cl f (some q)) c) :
    deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 ≤ 4 := by
  by_contra hsum
  set Q := cl f (some q) with hQ
  obtain ⟨w, hwQ, hcw⟩ := exists_of_deg hc
  have out : ∀ u ∈ ({c, a1, a2} : Finset V), u ∉ Q := fun u hu huQ => by
    rw [← hU, mem_cl] at hu
    rw [hQ, mem_cl, hu] at huQ
    exact absurd huQ (by simp)
  have main : ∀ a b : V, G.Adj c a → G.Adj c b → a ≠ b → ({c, a, b} : Finset V) = {c, a1, a2} →
      3 ≤ deg G Q a → 2 ≤ deg G Q b → False := by
    intro a b ha hb hab hset da db
    have Na : ∀ u ∈ Q, G.Adj a u := adj_of_deg3 hf da
    have hQc : Q.card = 3 := hf.1 _
    have hEc : (Q.erase w).card = 2 := by rw [card_erase_of_mem hwQ, hQc]
    have hE : IsC G (Q.erase w) := fun x hx y hy h =>
      hf.2 q x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) h
    have oc : c ∉ Q := out c (by simp)
    have oa : a ∉ Q := out a (hset ▸ by simp)
    have ob : b ∉ Q := out b (hset ▸ by simp)
    have build : ∀ s t : V, G.Adj c s → G.Adj s w → s ≠ t → ({c, s, t} : Finset V) = {c, a, b} →
        c ≠ t → s ∉ Q → t ∉ Q → (∀ u ∈ Q.erase w, G.Adj t u) → False := by
      intro s t cs sw hst hs ct os ot nt
      have T1 := isC_triple (G := G) cs hcw sw
      have T2 : IsC G (insert t (Q.erase w)) := isC_insert hE fun u hu _ => nt u hu
      have sne : s ≠ w := sw.ne
      refine hfac (factor_two hf q {c, s, w} (insert t (Q.erase w)) T1 T2
        (card_triple cs.ne hcw.ne sne)
        (by rw [card_insert_of_notMem fun h => ot (mem_of_mem_erase h), hEc]) ?_ ?_)
      · refine disjoint_left.2 fun u hu hu' => ?_
        simp only [mem_insert, mem_singleton] at hu
        rcases mem_insert.1 hu' with h' | h'
        · rcases hu with h | h | h
          · exact ct (h.symm.trans h')
          · exact hst (h.symm.trans h')
          · exact ot (h'.symm.trans h ▸ hwQ)
        · rcases hu with h | h | h
          · exact oc (h ▸ mem_of_mem_erase h')
          · exact os (h ▸ mem_of_mem_erase h')
          · exact (mem_erase.1 h').1 h
      · rw [hU, ← hset, ← hs, ← hQ]
        conv_rhs => rw [← insert_erase hwQ]
        ext u
        simp only [mem_union, mem_insert, mem_singleton]
        tauto
    by_cases hbw : G.Adj b w
    · refine build b a hb hbw hab.symm ?_ ha.ne ob oa fun u hu => Na u (mem_of_mem_erase hu)
      ext u; simp only [mem_insert, mem_singleton]; tauto
    · refine build a b ha (Na w hwQ) hab rfl hb.ne oa ob fun u hu => ?_
      have : Q.filter (G.Adj b) = Q.erase w := by
        refine eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hEc]; exact db)
        obtain ⟨hvQ, hbv⟩ := mem_filter.1 hv
        exact mem_erase.2 ⟨fun h => hbw (h ▸ hbv), hvQ⟩
      rw [← this] at hu
      exact (mem_filter.1 hu).2
  have l1 : deg G Q a1 ≤ 3 := deg_le3 hf _ _
  have l2 : deg G Q a2 ≤ 3 := deg_le3 hf _ _
  rcases Nat.lt_or_ge (deg G Q a1) 3 with h | h
  · exact main a2 a1 h2 h1 n3.symm (by ext u; simp only [mem_insert, mem_singleton]; tauto)
      (by omega) (by omega)
  · exact main a1 a2 h1 h2 n3 rfl h (by omega)

/-- Lemma 3.1, summed -/
theorem lemma31_sum (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {c a1 a2 : V}
    (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1) (n2 : c ≠ a2) (n3 : a1 ≠ a2)
    (h1 : G.Adj c a1) (h2 : G.Adj c a2) (hall : ∀ q, 0 < deg G (cl f (some q)) c) :
    deg G univ a1 + deg G univ a2 ≤ 4 * Fintype.card ι + 2 := by
  have := deg_uncovered_le hf hfac hU h1 h2
  have s : ∑ q, (deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2)
      ≤ ∑ _q : ι, 4 :=
    sum_le_sum fun q _ => lemma31 hf hfac hU n1 n2 n3 h1 h2 q (hall q)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at s
  rw [deg_sum f a1, deg_sum f a2]
  omega

/-- Lemma 3.2: the unique triangle missed by the centre consists of vertices of degree `< 2m` -/
theorem lemma32 (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {c a1 a2 : V} {m : ℕ}
    (hm : Fintype.card ι + 1 = m)
    (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1) (n2 : c ≠ a2) (n3 : a1 ≠ a2)
    (h1 : G.Adj c a1) (h2 : G.Adj c a2) (H1 : 2 * m ≤ deg G univ a1) (H2 : 2 * m ≤ deg G univ a2)
    (Hc : 2 * m ≤ deg G univ c + 1) (R : ι) (hR : deg G (cl f (some R)) c = 0)
    (huni : ∀ q, q ≠ R → 0 < deg G (cl f (some q)) c) :
    ∀ y ∈ cl f (some R), deg G univ y < 2 * m := by
  intro y hyR
  by_contra hy
  have ulem := deg_uncovered_le hf hfac hU h1 h2
  have le4 : ∀ q ∈ univ.erase R,
      deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 ≤ 4 := fun q hq =>
    lemma31 hf hfac hU n1 n2 n3 h1 h2 q (huni q (mem_erase.1 hq).1)
  have le4s := sum_le_sum le4
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul] at le4s
  have split := sum_erase_add univ
    (fun q => deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2) (mem_univ R)
  rw [sum_add_distrib (s := univ)] at split
  have r1 : deg G (cl f (some R)) a1 ≤ 3 := deg_le3 hf _ _
  have r2 : deg G (cl f (some R)) a2 ≤ 3 := deg_le3 hf _ _
  have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨R⟩
  have d1 := deg_sum (G := G) f a1
  have d2 := deg_sum (G := G) f a2
  have eqR : 3 ≤ deg G (cl f (some R)) a1 ∧ 3 ≤ deg G (cl f (some R)) a2 := by omega
  have eq4 : ∀ q ∈ univ.erase R,
      deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 = 4 := by
    refine (sum_eq_sum_iff_of_le le4).1 ?_
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
    omega
  have N1 := adj_of_deg3 hf eqR.1
  have N2 := adj_of_deg3 hf eqR.2
  have fa1 : f a1 = none := mem_cl.1 (hU ▸ by simp)
  have fy : f y = some R := mem_cl.1 hyR
  have hv : Valid G (sw f a1 y) := sw_valid hf fa1 fy fun z hz _ => N1 z hz
  have ay1 : a1 ≠ y := (N1 y hyR).ne
  have ay2 : a2 ≠ y := (N2 y hyR).ne
  have cy : c ≠ y := fun h => by
    have : f c = none := mem_cl.1 (hU ▸ by simp)
    rw [h, fy] at this
    exact absurd this (by simp)
  have hU' : cl (sw f a1 y) none = {a2, c, y} := by
    rw [sw_none fa1 fy, hU]
    ext u
    simp only [mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro (h | ⟨h, h' | h' | h'⟩)
      exacts [Or.inr (Or.inr h), Or.inr (Or.inl h'), absurd h' h, Or.inl h']
    · rintro (h | h | h)
      · exact Or.inr ⟨h ▸ n3.symm, Or.inr (Or.inr h)⟩
      · exact Or.inr ⟨h ▸ n1, Or.inl h⟩
      · exact Or.inl h
  have all : ∀ q, 0 < deg G (cl (sw f a1 y) (some q)) a2 := by
    intro q
    by_cases hq : q = R
    · obtain ⟨z, hz, hzy⟩ : ∃ z ∈ cl f (some R), z ≠ y := by
        obtain ⟨z, hz⟩ : ((cl f (some R)).erase y).Nonempty :=
          card_pos.1 (by rw [card_erase_of_mem hyR, hf.1]; omega)
        exact ⟨z, mem_of_mem_erase hz, (mem_erase.1 hz).1⟩
      rw [hq, sw_some fa1 fy]
      exact deg_pos (mem_insert_of_mem (mem_erase.2 ⟨hzy, hz⟩)) (N2 z hz)
    · rw [sw_other fa1 fy q hq]
      have := eq4 q (mem_erase.2 ⟨hq, mem_univ _⟩)
      have l1 : deg G (cl f (some q)) a1 ≤ 3 := deg_le3 hf _ _
      omega
  have := lemma31_sum hv hfac hU' n2.symm ay2 cy h2.symm (N2 y hyR) all
  omega

end LiZhang
end CliqueFactors

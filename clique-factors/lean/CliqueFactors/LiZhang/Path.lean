import CliqueFactors.LiZhang.L35

/-!
# Lemma 3.5, path case, and the assembled lemma
-/

namespace CliqueFactors
namespace LiZhang

open Finset
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι} {m : ℕ} {ρ : V → ℕ} {t s : ℕ}

/-- number of pairs (path centre, tile missed by it) -/
noncomputable def nu (G : SimpleGraph V) (f : V → Option ι) : ℕ :=
  ∑ c ∈ (cl f none).filter (fun c => deg G (cl f none) c = 2),
    (univ.filter fun q => deg G (cl f (some q)) c = 0).card

theorem nu_path {a b c : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (n3 : b ≠ c) (ab : G.Adj a b) (ac : G.Adj a c) (bc : ¬ G.Adj b c) :
    nu G f = (univ.filter fun q => deg G (cl f (some q)) a = 0).card := by
  unfold nu
  have : (cl f none).filter (fun c => deg G (cl f none) c = 2) = {a} := by
    rw [hU]
    ext v
    rw [mem_filter, mem_singleton]
    have da : deg G {a, b, c} a = 2 := by rw [deg_three n1 n2 n3]; simp [ab, ac]
    have db : deg G {a, b, c} b = 1 := by rw [deg_three n1 n2 n3]; simp [ab.symm, bc]
    have dc : deg G {a, b, c} c = 1 := by
      have cb : ¬ G.Adj c b := fun h => bc h.symm
      rw [deg_three n1 n2 n3]; simp [ac.symm, cb]
    constructor
    · rintro ⟨hv, h2⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h
      · exact h
      · rw [h, db] at h2; exact absurd h2 (by decide)
      · rw [h, dc] at h2; exact absurd h2 (by decide)
    · intro h
      rw [h]; exact ⟨mem_insert_self _ _, da⟩
  rw [this, sum_singleton]

/-- inserting an end `b` and releasing a neighbour `y` of the other end `a` makes `a` the centre -/
theorem move (h : Good G m ρ t s f) (hfac : ¬ HasCliqueFactor G 3) {a b c y : V} {q : ι}
    (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c)
    (ac : G.Adj a c) (hy : y ∈ cl f (some q)) (Hy : 2 * m ≤ deg G univ y) (ay : G.Adj a y)
    (hadj : ∀ z ∈ cl f (some q), z ≠ y → G.Adj b z)
    (hw : ∃ z ∈ cl f (some q), z ≠ y ∧ G.Adj a z)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f)
    (E4 : edgesU G f = 4)
    (hmin : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g = 4 → nu G f ≤ nu G g) :
    nu G f ≤ (univ.filter fun q => deg G (cl f (some q)) a = 0).card := by
  have fb : f b = none := mem_cl.1 (hU ▸ by simp)
  have fy : f y = some q := mem_cl.1 hy
  have h' := h.swap fb fy hadj Hy
  have U' : cl (sw f b y) none = {a, c, y} := by
    have hU2 : cl f none = {b, a, c} := by rw [hU]; exact Finset.insert_comm _ _ _
    exact sw_U hU2 n1.symm n3 fy
  have any : a ≠ y := ay.ne
  have cy : c ≠ y := ne_of_U hU (by simp) fy
  have ncy : ¬ G.Adj c y := fun c' => no_triangle h'.valid hfac U' ac ay c'
  have E' : edgesU G (sw f b y) = 4 := by
    rw [edges_three U' n2 any cy, if_pos ac, if_pos ay, if_neg ncy]
  have le := hmin _ h' E'
  rw [nu_path U' n2 any cy ac ay ncy] at le
  refine le.trans (card_le_card fun q' hq' => ?_)
  rw [mem_filter] at hq' ⊢
  refine ⟨mem_univ _, ?_⟩
  by_cases e : q' = q
  · exfalso
    obtain ⟨z, hz, zy, az⟩ := hw
    have : 0 < deg G (cl (sw f b y) (some q')) a := by
      rw [e, sw_some fb fy]
      exact deg_pos (mem_insert_of_mem (mem_erase.2 ⟨zy, hz⟩)) az
    omega
  · rw [← sw_other fb fy q' e]; exact hq'.2

set_option maxHeartbeats 1000000 in
theorem case_path (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : Good G m ρ t s f) {c a1 a2 : V} (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1)
    (n2 : c ≠ a2) (n3 : a1 ≠ a2) (h1 : G.Adj c a1) (h2 : G.Adj c a2) (h12 : ¬ G.Adj a1 a2)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f)
    (hmin : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g = 4 → nu G f ≤ nu G g) :
    Conclusion G ι m ρ t s := by
  have hf := h.valid
  have E4 : edgesU G f = 4 := by
    rw [edges_three hU n1 n2 n3]; simp [h1, h2, h12]
  have Hc := h.high c (by rw [hU]; simp)
  have H1 := h.high a1 (by rw [hU]; simp)
  have H2 := h.high a2 (by rw [hU]; simp)
  have nuc : nu G f = (univ.filter fun q => deg G (cl f (some q)) c = 0).card :=
    nu_path hU n1 n2 n3 h1 h2 h12
  set Z := univ.filter fun q => deg G (cl f (some q)) c = 0 with hZ
  have U1 : cl f none = {a1, a2, c} := by
    rw [hU]; ext v; simp only [mem_insert, mem_singleton]; tauto
  have U2 : cl f none = {a2, a1, c} := by rw [U1]; exact Finset.insert_comm _ _ _
  have s4 : ∀ q, q ∉ Z → deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 ≤ 4 := by
    intro q hq
    refine lemma31 hf hfac hU n1 n2 n3 h1 h2 q (Nat.pos_of_ne_zero fun e => hq ?_)
    exact mem_filter.2 ⟨mem_univ _, e⟩
  have three : ∀ q (v : V), deg G (cl f (some q)) v ≤ 3 := fun q v => deg_le3 hf _ _
  have sumge : 4 * m ≤ (∑ q, (deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2)) + 2 := by
    have e1 : deg G (cl f none) a1 = 1 := by
      rw [hU, deg_three n1 n2 n3]; simp [h1.symm, h12]
    have e2 : deg G (cl f none) a2 = 1 := by
      have h21 : ¬ G.Adj a2 a1 := fun h => h12 h.symm
      rw [hU, deg_three n1 n2 n3]; simp [h2.symm, h21]
    have d1 := deg_sum (G := G) f a1
    have d2 := deg_sum (G := G) f a2
    rw [sum_add_distrib]
    omega
  -- bound `B q` = 6 on `Z`, `b` outside
  have split : ∀ x y : ℕ, ∑ q : ι, (if q ∈ Z then x else y)
      = x * Z.card + y * (Fintype.card ι - Z.card) := by
    intro x y
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, filter_univ_mem,
      filter_not, filter_univ_mem, card_univ_diff, mul_comm, mul_comm (_ - _)]
  have Zle : Z.card ≤ Fintype.card ι := card_le_univ _
  set n1' := (univ.filter fun q => deg G (cl f (some q)) a1 = 0).card with hn1
  set n2' := (univ.filter fun q => deg G (cl f (some q)) a2 = 0).card with hn2
  have both : n1' + n2' + 2 ≤ 2 * Z.card := by
    have p : ∀ q ∈ (univ : Finset ι),
        (deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2)
          + ((if deg G (cl f (some q)) a1 = 0 then 1 else 0)
            + (if deg G (cl f (some q)) a2 = 0 then 1 else 0))
          ≤ if q ∈ Z then 6 else 4 := by
      intro q _
      have := three q a1
      have := three q a2
      by_cases hq : q ∈ Z
      · rw [if_pos hq]; split_ifs <;> omega
      · rw [if_neg hq]; have := s4 q hq; split_ifs <;> omega
    have := sum_le_sum p
    rw [split, sum_add_distrib, sum_add_distrib (f := fun q =>
      if deg G (cl f (some q)) a1 = 0 then 1 else 0), ← card_filter, ← card_filter,
      ← hn1, ← hn2] at this
    omega
  -- the insertion lemma, specialised
  have mv : ∀ (a b : V), cl f none = {a, b, c} → a ≠ b → a ≠ c → b ≠ c → G.Adj a c →
      ∀ q (y : V), y ∈ cl f (some q) → 2 * m ≤ deg G univ y → G.Adj a y →
      (∀ z ∈ cl f (some q), z ≠ y → G.Adj b z) →
      (∃ z ∈ cl f (some q), z ≠ y ∧ G.Adj a z) →
      Z.card ≤ (univ.filter fun q => deg G (cl f (some q)) a = 0).card := by
    intro a b hU' m1 m2 m3 ac q y hy Hy ay hadj hw
    rw [← nuc]
    exact move h hfac hU' m1 m2 m3 ac hy Hy ay hadj hw hmax E4 hmin
  have other : ∀ q, ∀ y ∈ cl f (some q), ∃ z ∈ cl f (some q), z ≠ y := by
    intro q y _
    exact exists_mem_ne (by rw [hf.1]; omega) y
  -- the claim for one ordering `(a, b)` of the ends
  have main : ∀ (a b : V), cl f none = {a, b, c} → a ≠ b → a ≠ c → b ≠ c → G.Adj a c →
      (univ.filter fun q => deg G (cl f (some q)) a = 0).card < Z.card →
      (∃ q ∈ Z, 5 ≤ deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2) →
      (∀ q ∈ Z, 6 ≤ deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 →
        Conclusion G ι m ρ t s) := by
    intro a b hU' m1 m2 m3 ac lt _ q _ h6
    have := three q a1
    have := three q a2
    have full : ∀ v ∈ ({a1, a2} : Finset V), ∀ u ∈ cl f (some q), G.Adj v u := by
      intro v hv
      rcases mem_insert.1 hv with hv | hv
      · rw [hv]; exact adj_of_deg3 hf (by omega)
      · rw [mem_singleton.1 hv]; exact adj_of_deg3 hf (by omega)
    have ends : ∀ v, v = a ∨ v = b → v ∈ ({a1, a2} : Finset V) := by
      intro v hv
      have vU : v ∈ cl f none := by
        rw [hU']; rcases hv with h | h <;> rw [h] <;> simp
      have vc : v ≠ c := by rcases hv with h | h <;> rw [h] <;> assumption
      rw [hU] at vU
      rcases mem_insert.1 vU with h | h
      · exact absurd h vc
      · exact h
    have Na := full a (ends a (Or.inl rfl))
    have Nb := full b (ends b (Or.inr rfl))
    refine ⟨f, h, q, low_of_max fun y hy Hy => ?_, a, by rw [hU']; simp, Na⟩
    obtain ⟨z, hz, zy⟩ := other q y hy
    have := mv a b hU' m1 m2 m3 ac q y hy Hy (Na y hy) (fun z hz _ => Nb z hz)
      ⟨z, hz, zy, Na z hz⟩
    omega
  -- some tile of `Z` has weight at least five
  have ex5 : ∃ q ∈ Z, 5 ≤ deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 := by
    by_contra c5
    have : ∑ q, (deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2) ≤ ∑ _q : ι, 4 := by
      refine sum_le_sum fun q _ => ?_
      by_cases hq : q ∈ Z
      · have : ¬ 5 ≤ deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 :=
          fun c => c5 ⟨q, hq, c⟩
        omega
      · exact s4 q hq
    rw [sum_const, card_univ, smul_eq_mul] at this
    omega
  by_cases ex6 : ∃ q ∈ Z, 6 ≤ deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2
  · obtain ⟨q, hq, h6⟩ := ex6
    rcases (show n1' < Z.card ∨ n2' < Z.card by omega) with lt | lt
    · exact main a1 a2 U1 n3 n1.symm n2.symm h1.symm lt ex5 q hq h6
    · exact main a2 a1 U2 n3.symm n2.symm n1.symm h2.symm lt ex5 q hq h6
  -- no tile of `Z` has weight six: both end counts are small
  have le5 : ∀ q ∈ Z, deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 ≤ 5 := by
    intro q hq
    have : ¬ 6 ≤ deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 :=
      fun c => ex6 ⟨q, hq, c⟩
    omega
  have small : ∀ a, a = a1 ∨ a = a2 →
      (univ.filter fun q => deg G (cl f (some q)) a = 0).card < Z.card := by
    intro a ha
    have p : ∀ q ∈ (univ : Finset ι),
        (deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2)
          + (if deg G (cl f (some q)) a = 0 then 1 else 0) ≤ if q ∈ Z then 5 else 4 := by
      intro q _
      have := three q a1
      have := three q a2
      have z0 : deg G (cl f (some q)) a = 0 →
          deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 ≤ 3 := by
        intro e; rcases ha with ha | ha <;> rw [ha] at e <;> omega
      by_cases hq : q ∈ Z
      · rw [if_pos hq]; have := le5 q hq; split_ifs with e
        · have := z0 e; omega
        · omega
      · rw [if_neg hq]; have := s4 q hq; split_ifs with e
        · have := z0 e; omega
        · omega
    have := sum_le_sum p
    rw [split, sum_add_distrib, ← card_filter] at this
    omega
  obtain ⟨q, hq, h5⟩ := ex5
  -- order the ends so that `a` sees the whole tile and `b` sees two of it
  obtain ⟨a, b, hU', m1, m2, m3, ac, bc, da, db, na, nb⟩ : ∃ a b, cl f none = {a, b, c} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a c ∧ G.Adj b c ∧ 3 ≤ deg G (cl f (some q)) a ∧
      2 ≤ deg G (cl f (some q)) b ∧
      (univ.filter fun q => deg G (cl f (some q)) a = 0).card < Z.card ∧
      (univ.filter fun q => deg G (cl f (some q)) b = 0).card < Z.card := by
    have := three q a1
    have := three q a2
    rcases Nat.lt_or_ge (deg G (cl f (some q)) a1) 3 with l | l
    · exact ⟨a2, a1, U2, n3.symm, n2.symm, n1.symm, h2.symm, h1.symm, by omega, by omega,
        small _ (Or.inr rfl), small _ (Or.inl rfl)⟩
    · exact ⟨a1, a2, U1, n3, n1.symm, n2.symm, h1.symm, h2.symm, l, by omega,
        small _ (Or.inl rfl), small _ (Or.inr rfl)⟩
  have Na := adj_of_deg3 hf da
  obtain ⟨z, hz, Nb⟩ := deg_ge_two (G := G) (v := b) (hf.1 (some q)) db
  obtain ⟨r, r', p1, p2, p3, hq'⟩ := split_three (hf.1 (some q)) hz
  have rq : r ∈ cl f (some q) := by rw [hq']; simp
  have r'q : r' ∈ cl f (some q) := by rw [hq']; simp
  refine ⟨f, h, q, low_of_max fun y hy Hy => ?_, a, by rw [hU']; simp, Na⟩
  by_cases yz : y = z
  · have := mv a b hU' m1 m2 m3 ac q y hy Hy (Na y hy)
      (fun w hw hwy => Nb w hw (yz ▸ hwy)) ⟨r, rq, yz ▸ p1.symm, Na r rq⟩
    omega
  · have hU3 : cl f none = {b, a, c} := by rw [hU']; exact Finset.insert_comm _ _ _
    have by' : G.Adj b y := Nb y hy yz
    obtain ⟨w, hw, wy, wz⟩ : ∃ w ∈ cl f (some q), w ≠ y ∧ w ≠ z := by
      by_cases yr : y = r
      · exact ⟨r', r'q, yr ▸ p3.symm, p2.symm⟩
      · exact ⟨r, rq, Ne.symm yr, p1.symm⟩
    have := mv b a hU3 m1.symm m3 m2 bc q y hy Hy by' (fun w hw _ => Na w hw)
      ⟨w, hw, wy, Nb w hw wz⟩
    omega

/-- Lemma 3.5 -/
theorem lemma35 (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h0 : Good G m ρ t s f) : Conclusion G ι m ρ t s := by
  set S := univ.filter fun g : V → Option ι => Good G m ρ t s g with hS
  have Sne : S.Nonempty := ⟨f, mem_filter.2 ⟨mem_univ _, h0⟩⟩
  obtain ⟨g1, hg1, max1⟩ := exists_max_image S (edgesU G) Sne
  set T := S.filter fun g => edgesU G g = edgesU G g1 with hT
  obtain ⟨g, hg, min2⟩ := exists_min_image T (nu G)
    ⟨g1, mem_filter.2 ⟨hg1, rfl⟩⟩
  obtain ⟨gS, gE⟩ := mem_filter.1 hg
  have G' : Good G m ρ t s g := (mem_filter.1 gS).2
  have hf := G'.valid
  have hmax : ∀ k : V → Option ι, Good G m ρ t s k → edgesU G k ≤ edgesU G g := fun k hk => by
    rw [gE]; exact max1 k (mem_filter.2 ⟨mem_univ _, hk⟩)
  have hmin : ∀ k : V → Option ι, Good G m ρ t s k → edgesU G k = edgesU G g → nu G g ≤ nu G k :=
    fun k hk e => min2 k (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hk⟩, e.trans gE⟩)
  obtain ⟨a, b, c, n1, n2, n3, hU⟩ := card_eq_three.1 (card_uncovered hf)
  have E := edges_three (G := G) hU n1 n2 n3
  have path : ∀ x y z : V, cl g none = {x, y, z} → x ≠ y → x ≠ z → y ≠ z → G.Adj x y →
      G.Adj x z → ¬ G.Adj y z → Conclusion G ι m ρ t s := by
    intro x y z hU' m1 m2 m3 e1 e2 e3
    have E4 : edgesU G g = 4 := by
      rw [edges_three hU' m1 m2 m3]; simp [e1, e2, e3]
    exact case_path hm hfac G' hU' m1 m2 m3 e1 e2 e3 hmax
      fun k hk e => hmin k hk (e.trans E4.symm)
  have rot1 : cl g none = {b, a, c} := by rw [hU]; exact Finset.insert_comm _ _ _
  have rot2 : cl g none = {c, a, b} := by
    rw [hU]; ext v; simp only [mem_insert, mem_singleton]; tauto
  have rot3 : cl g none = {a, c, b} := by
    rw [hU]; ext v; simp only [mem_insert, mem_singleton]; tauto
  have rot4 : cl g none = {b, c, a} := by
    rw [hU]; ext v; simp only [mem_insert, mem_singleton]; tauto
  by_cases ab : G.Adj a b <;> by_cases ac : G.Adj a c <;> by_cases bc : G.Adj b c
  · exact (no_triangle hf hfac hU ab ac bc).elim
  · exact path a b c hU n1 n2 n3 ab ac bc
  · exact path b a c rot1 n1.symm n3 n2 ab.symm bc ac
  · exact case_edge hm hfac G' hU n1 n2 n3 ab ac bc hmax
  · exact path c a b rot2 n2.symm n3.symm n1 ac.symm bc.symm ab
  · exact case_edge hm hfac G' rot3 n2 n1 n3.symm ac ab (fun h => bc h.symm) hmax
  · exact case_edge hm hfac G' rot4 n3 n1.symm n2.symm bc (fun h => ab h.symm)
      (fun h => ac h.symm) hmax
  · refine case_indep hm hfac G' ?_ hmax
    rw [E]; simp [ab, ac, bc]

end LiZhang
end CliqueFactors

import CliqueFactors.LiZhang.Main

/-!
# Lemma 3.5 of Li and Zhang
-/

namespace CliqueFactors
namespace LiZhang

open Finset
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι} {m : ℕ}

/-- the triangles lying entirely in the low-degree set -/
noncomputable def lowT (G : SimpleGraph V) (m : ℕ) (f : V → Option ι) : Finset ι :=
  univ.filter fun q => ∀ v ∈ cl f (some q), deg G univ v < 2 * m

noncomputable def psi (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) (f : V → Option ι) : ℕ :=
  ∑ q ∈ lowT G m f, (cl f (some q)).sup ρ

/-- valid tiling with high-degree uncovered vertices and prescribed `t`, `Ψ` -/
structure Good (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) (t s : ℕ) (f : V → Option ι) : Prop where
  valid : Valid G f
  high : ∀ u ∈ cl f none, 2 * m ≤ deg G univ u
  t : (lowT G m f).card = t
  s : psi G m ρ f = s

theorem mem_lowT {f : V → Option ι} {q : ι} :
    q ∈ lowT G m f ↔ ∀ v ∈ cl f (some q), deg G univ v < 2 * m := by simp [lowT]

variable {ρ : V → ℕ} {t s : ℕ} {x y : V} {q : ι}

/-- exchanging high for high preserves everything -/
theorem Good.swap (h : Good G m ρ t s f) (hx : f x = none) (hy : f y = some q)
    (hadj : ∀ z ∈ cl f (some q), z ≠ y → G.Adj x z) (Hy : 2 * m ≤ deg G univ y) :
    Good G m ρ t s (sw f x y) := by
  have Hx := h.high x (mem_cl.2 hx)
  have e : lowT G m (sw f x y) = lowT G m f := by
    ext q'
    rw [mem_lowT, mem_lowT]
    by_cases hq : q' = q
    · subst hq
      refine iff_of_false (fun c => ?_) fun c => ?_
      · have := c x (by rw [sw_some hx hy]; exact mem_insert_self _ _); omega
      · have := c y (mem_cl.2 hy); omega
    · rw [sw_other hx hy q' hq]
  refine ⟨sw_valid h.valid hx hy hadj, ?_, by rw [e]; exact h.t, ?_⟩
  · rw [sw_none hx hy]
    intro u hu
    rcases mem_insert.1 hu with hu | hu
    · rw [hu]; exact Hy
    · exact h.high u (mem_of_mem_erase hu)
  · rw [← h.s]
    unfold psi
    rw [e]
    refine sum_congr rfl fun q' hq' => ?_
    have : q' ≠ q := fun hq => by
      rw [hq, mem_lowT] at hq'
      have := hq' y (mem_cl.2 hy); omega
    rw [sw_other hx hy q' this]

/-- number of ordered adjacent pairs among the uncovered vertices -/
noncomputable def edgesU (G : SimpleGraph V) (f : V → Option ι) : ℕ :=
  ∑ u ∈ cl f none, deg G (cl f none) u

theorem edges_three {a b c : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (n3 : b ≠ c) : edgesU G f = 2 * ((if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0)
      + (if G.Adj b c then 1 else 0)) := by
  unfold edgesU
  rw [hU, sum_insert (by simp [n1, n2]), sum_pair n3, deg_three n1 n2 n3, deg_three n1 n2 n3,
    deg_three n1 n2 n3]
  simp only [SimpleGraph.irrefl, if_false, G.adj_comm b a, G.adj_comm c a, G.adj_comm c b]
  omega

theorem sw_U {a b c : V} {y : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (hy : f y = some q) : cl (sw f a y) none = {b, c, y} := by
  have ha : f a = none := mem_cl.1 (hU ▸ by simp)
  rw [sw_none ha hy, hU]
  ext v
  simp only [mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (h | ⟨h, h' | h' | h'⟩)
    exacts [Or.inr (Or.inr h), absurd h' h, Or.inl h', Or.inr (Or.inl h')]
  · rintro (h | h | h)
    · exact Or.inr ⟨h ▸ n1.symm, Or.inr (Or.inl h)⟩
    · exact Or.inr ⟨h ▸ n2.symm, Or.inr (Or.inr h)⟩
    · exact Or.inl h

theorem ne_of_U {a y : V} {S : Finset V} (hU : cl f none = S) (ha : a ∈ S) (hy : f y = some q) :
    a ≠ y := fun h => by
  have : f a = none := mem_cl.1 (hU ▸ ha)
  rw [h, hy] at this
  exact absurd this (by simp)

theorem no_triangle (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {a b c : V}
    (hU : cl f none = {a, b, c}) (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) : False := by
  have h := isC_triple h1 h2 h3
  rw [← hU] at h
  refine hfac (factor_of f hf.1 fun c' => ?_)
  match c' with
  | none => exact h
  | some q => exact hf.2 q

/-- two disjoint triangles covering the uncovered vertices and a tile -/
theorem no_two (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) (q : ι) {a b c d e g : V}
    (hU : cl f none = {a, b, c}) (hq : cl f (some q) = {d, e, g}) (n : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (n' : d ≠ e ∧ d ≠ g ∧ e ≠ g)
    (h1 : G.Adj a b) (h2 : G.Adj a d) (h3 : G.Adj b d) (h4 : G.Adj c e) (h5 : G.Adj c g)
    (h6 : G.Adj e g) : False := by
  have out : ∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({d, e, g} : Finset V), u ≠ v := by
    intro u hu v hv h
    rw [← hU, mem_cl] at hu
    rw [← hq, mem_cl] at hv
    rw [h, hv] at hu
    exact absurd hu (by simp)
  have ad : a ≠ d := out a (by simp) d (by simp)
  have ae : a ≠ e := out a (by simp) e (by simp)
  have ag : a ≠ g := out a (by simp) g (by simp)
  have bd : b ≠ d := out b (by simp) d (by simp)
  have be : b ≠ e := out b (by simp) e (by simp)
  have bg : b ≠ g := out b (by simp) g (by simp)
  have cd' : c ≠ d := out c (by simp) d (by simp)
  have ce : c ≠ e := h4.ne
  have cg : c ≠ g := h5.ne
  refine hfac (factor_two hf q {a, b, d} {c, e, g} (isC_triple h1 h2 h3) (isC_triple h4 h5 h6)
    (card_triple n.1 ad bd) (card_triple ce cg n'.2.2) ?_ ?_)
  · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    exact ⟨⟨n.2.1, ae, ag⟩, ⟨n.2.2, be, bg⟩, cd'.symm, n'.1, n'.2.1⟩
  · rw [hU, hq]
    ext v
    simp only [mem_union, mem_insert, mem_singleton]
    tauto

theorem deg_ge_two {S : Finset V} {v : V} (hS : S.card = 3) (h : 2 ≤ deg G S v) :
    ∃ y ∈ S, ∀ z ∈ S, z ≠ y → G.Adj v z := by
  by_cases h3 : 3 ≤ deg G S v
  · obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < S.card)
    refine ⟨y, hy, fun z hz _ => ?_⟩
    have : S.filter (G.Adj v) = S :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hS]; exact h3)
    rw [← this] at hz
    exact (mem_filter.1 hz).2
  · have c := card_filter_add_card_filter_not (s := S) (G.Adj v)
    change deg G S v + _ = _ at c
    obtain ⟨y, hy⟩ := card_eq_one.1 (show (S.filter fun z => ¬ G.Adj v z).card = 1 by omega)
    have : y ∈ S.filter fun z => ¬ G.Adj v z := by rw [hy]; simp
    refine ⟨y, (mem_filter.1 this).1, fun z hz hzy => ?_⟩
    by_contra hn
    have : z ∈ S.filter fun z => ¬ G.Adj v z := mem_filter.2 ⟨hz, hn⟩
    rw [hy, mem_singleton] at this
    exact hzy this

def Conclusion (G : SimpleGraph V) (ι : Type*) [Fintype ι] (m : ℕ) (ρ : V → ℕ) (t s : ℕ) : Prop :=
  ∃ f : V → Option ι, Good G m ρ t s f ∧
    ∃ R ∈ lowT G m f, ∃ u ∈ cl f none, ∀ v ∈ cl f (some R), G.Adj u v

theorem low_of_max {f : V → Option ι} {R : ι}
    (h : ∀ y ∈ cl f (some R), 2 * m ≤ deg G univ y → False) : R ∈ lowT G m f :=
  mem_lowT.2 fun v hv => by
    by_contra c
    exact h v hv (by omega)

/-! ### Case 1: the uncovered vertices are independent -/

theorem case_indep (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : Good G m ρ t s f) (hE : edgesU G f = 0)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f) :
    Conclusion G ι m ρ t s := by
  have hf := h.valid
  have indep : ∀ u ∈ cl f none, deg G (cl f none) u = 0 := fun u hu =>
    (sum_eq_zero_iff.1 hE) u hu
  have exch : ∀ u ∈ cl f none, ∀ q, ∀ y ∈ cl f (some q), 2 * m ≤ deg G univ y →
      (∀ z ∈ cl f (some q), z ≠ y → G.Adj u z) → ∀ w ∈ cl f none, w ≠ u → ¬ G.Adj w y := by
    intro u hu q y hy Hy hadj w hw hwu hwy
    have h' := h.swap (mem_cl.1 hu) (mem_cl.1 hy) hadj Hy
    have le := hmax _ h'
    rw [hE] at le
    have U' := sw_none (mem_cl.1 hu) (mem_cl.1 hy)
    have wm : w ∈ cl (sw f u y) none := by
      rw [U']; exact mem_insert_of_mem (mem_erase.2 ⟨hwu, hw⟩)
    have ym : y ∈ cl (sw f u y) none := by rw [U']; exact mem_insert_self _ _
    have := (sum_eq_zero_iff.1 (Nat.le_zero.1 le)) w wm
    exact (deg_eq_zero.1 this) y ym hwy
  have six : ∀ q, ∀ y ∈ cl f (some q), 2 * m ≤ deg G univ y →
      ∑ u ∈ cl f none, deg G (cl f (some q)) u ≤ 6 := by
    intro q y hy Hy
    set r := (cl f none).filter fun u => G.Adj u y with hr
    have three : ∀ u, deg G (cl f (some q)) u ≤ 3 := fun u => deg_le3 hf _ _
    have nadj : ∀ u, ¬ G.Adj u y → deg G (cl f (some q)) u ≤ 2 := by
      intro u hu
      by_contra c
      exact hu (adj_of_deg3 hf (by omega) y hy)
    have card3 := card_uncovered hf
    rcases Nat.lt_or_ge r.card 2 with hr2 | hr2
    · rcases Nat.eq_zero_or_pos r.card with h0 | h0
      · rw [card_eq_zero, hr, filter_eq_empty_iff] at h0
        have := sum_le_card_nsmul (cl f none) (fun u => deg G (cl f (some q)) u) 2
          fun u hu => nadj u (h0 hu)
        rw [card3, smul_eq_mul] at this
        omega
      · obtain ⟨a, ha⟩ := card_eq_one.1 (show r.card = 1 by omega)
        have am : a ∈ r := by rw [ha]; simp
        obtain ⟨aU, ay⟩ := mem_filter.1 am
        have le1 : ∀ u ∈ (cl f none).erase a, deg G (cl f (some q)) u ≤ 1 := by
          intro u hu
          obtain ⟨ua, uU⟩ := mem_erase.1 hu
          have nuy : ¬ G.Adj u y := fun c => by
            have : u ∈ r := mem_filter.2 ⟨uU, c⟩
            rw [ha, mem_singleton] at this
            exact ua this
          by_contra c
          obtain ⟨z, hz, hz'⟩ := deg_ge_two (G := G) (v := u) (hf.1 (some q)) (by omega)
          have zy : z = y := by
            by_contra zy
            exact nuy (hz' y hy (Ne.symm zy))
          subst zy
          exact exch u uU q z hy Hy hz' a aU ua.symm ay
        have : ∑ u ∈ (cl f none).erase a, deg G (cl f (some q)) u
            ≤ ((cl f none).erase a).card • 1 := sum_le_card_nsmul _ _ 1 le1
        rw [card_erase_of_mem aU, card3, smul_eq_mul] at this
        rw [← sum_erase_add _ _ aU]
        have := three a
        omega
    · have le2 : ∀ u ∈ cl f none, deg G (cl f (some q)) u ≤ 2 := by
        intro u hu
        by_contra c
        have N := adj_of_deg3 hf (c := some q) (v := u) (by omega)
        obtain ⟨w, hw, wu⟩ := exists_mem_ne (by omega : 1 < r.card) u
        obtain ⟨wU, wy⟩ := mem_filter.1 hw
        exact exch u hu q y hy Hy (fun z hz _ => N z hz) w wU wu wy
      have := sum_le_card_nsmul _ _ 2 le2
      rw [card3, smul_eq_mul] at this
      omega
  -- some tile receives at least 7
  obtain ⟨R, hR⟩ : ∃ R, 7 ≤ ∑ u ∈ cl f none, deg G (cl f (some R)) u := by
    by_contra c
    push Not at c
    have le : ∑ q, ∑ u ∈ cl f none, deg G (cl f (some q)) u ≤ ∑ _q : ι, 6 :=
      sum_le_sum fun q _ => by have := c q; omega
    rw [sum_const, card_univ, smul_eq_mul, sum_comm] at le
    have ge : ∑ u ∈ cl f none, 2 * m ≤ ∑ u ∈ cl f none, ∑ q, deg G (cl f (some q)) u := by
      refine sum_le_sum fun u hu => ?_
      have := h.high u hu
      rw [deg_sum f u, indep u hu, zero_add] at this
      exact this
    rw [sum_const, card_uncovered hf, smul_eq_mul] at ge
    omega
  have low : R ∈ lowT G m f := low_of_max fun y hy Hy => by
    have := six R y hy Hy; omega
  obtain ⟨u, hu, h3⟩ : ∃ u ∈ cl f none, 3 ≤ deg G (cl f (some R)) u := by
    by_contra c
    push Not at c
    have := sum_le_card_nsmul (cl f none) (fun u => deg G (cl f (some R)) u) 2
      fun u hu => by have := c u hu; omega
    rw [card_uncovered hf, smul_eq_mul] at this
    omega
  exact ⟨f, h, R, low, u, hu, adj_of_deg3 hf h3⟩

/-! ### Case 2: one edge among the uncovered vertices -/

set_option maxHeartbeats 1000000 in
theorem case_edge (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : Good G m ρ t s f) {a b c : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (n3 : b ≠ c) (ab : G.Adj a b) (ac : ¬ G.Adj a c) (bc : ¬ G.Adj b c)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f) :
    Conclusion G ι m ρ t s := by
  have hf := h.valid
  have E2 : edgesU G f = 2 := by
    rw [edges_three hU n1 n2 n3]; simp [ab, ac, bc]
  have Ha := h.high a (by rw [hU]; simp)
  have Hb := h.high b (by rw [hU]; simp)
  have Hc := h.high c (by rw [hU]; simp)
  have fa : f a = none := mem_cl.1 (hU ▸ by simp)
  have fb : f b = none := mem_cl.1 (hU ▸ by simp)
  have fc : f c = none := mem_cl.1 (hU ▸ by simp)
  -- no exchange may create a second edge
  have two : ∀ g : V → Option ι, Good G m ρ t s g → ∀ u v w : V, cl g none = {u, v, w} →
      u ≠ v → u ≠ w → v ≠ w → G.Adj u v → (G.Adj u w ∨ G.Adj v w) → False := by
    intro g hg u v w hU' m1 m2 m3 e1 e2
    have le := hmax g hg
    rw [edges_three hU' m1 m2 m3, E2, if_pos e1] at le
    rcases e2 with e2 | e2 <;> rw [if_pos e2] at le <;> split_ifs at le <;> omega
  -- the weight of a tile
  have key : ∀ q, deg G (cl f (some q)) a + deg G (cl f (some q)) b
        + 2 * deg G (cl f (some q)) c ≤ 9 ∧
      (deg G (cl f (some q)) a + deg G (cl f (some q)) b + 2 * deg G (cl f (some q)) c = 9 →
        q ∈ lowT G m f ∧ ∃ u ∈ cl f none, ∀ v ∈ cl f (some q), G.Adj u v) := by
    intro q
    have a3 : deg G (cl f (some q)) a ≤ 3 := deg_le3 hf _ _
    have b3 : deg G (cl f (some q)) b ≤ 3 := deg_le3 hf _ _
    have c3 : deg G (cl f (some q)) c ≤ 3 := deg_le3 hf _ _
    rcases Nat.lt_or_ge (deg G (cl f (some q)) c) 2 with hc | hc
    · exact ⟨by omega, fun e => absurd e (by omega)⟩
    obtain ⟨z, hz, Nc⟩ := deg_ge_two (G := G) (v := c) (hf.1 (some q)) hc
    obtain ⟨r, r', m1, m2, m3, hq⟩ := split_three (hf.1 (some q)) hz
    have rq : r ∈ cl f (some q) := by rw [hq]; simp
    have r'q : r' ∈ cl f (some q) := by rw [hq]; simp
    have cr : G.Adj c r := Nc r rq m1.symm
    have cr' : G.Adj c r' := Nc r' r'q m2.symm
    have rr' : G.Adj r r' := hf.2 q r rq r' r'q m3
    have dg : ∀ v, deg G (cl f (some q)) v = (if G.Adj v z then 1 else 0)
        + (if G.Adj v r then 1 else 0) + (if G.Adj v r' then 1 else 0) := fun v => by
      rw [hq, deg_three m1 m2 m3]
    have noz : G.Adj a z → G.Adj b z → False := fun h1 h2 =>
      no_two hf hfac q hU hq ⟨n1, n2, n3⟩ ⟨m1, m2, m3⟩ ab h1 h2 cr cr' rr'
    have nozz : (if G.Adj a z then 1 else 0) + (if G.Adj b z then 1 else 0) ≤ 1 := by
      by_cases h1 : G.Adj a z
      · have h2 : ¬ G.Adj b z := noz h1
        simp [h1, h2]
      · simp [h1]; split_ifs <;> omega
    by_cases cz : G.Adj c z
    · -- `c` sees the whole tile
      have c3' : deg G (cl f (some q)) c = 3 := by rw [dg]; simp [cz, cr, cr']
      have one : ∀ y ∈ cl f (some q), G.Adj a y → G.Adj b y → False := by
        intro y hy h1 h2
        obtain ⟨y1, y2, p1, p2, p3, hq'⟩ := split_three (hf.1 (some q)) hy
        have y1q : y1 ∈ cl f (some q) := by rw [hq']; simp
        have y2q : y2 ∈ cl f (some q) := by rw [hq']; simp
        have cq : ∀ v ∈ cl f (some q), G.Adj c v := adj_of_deg3 hf (by omega)
        exact no_two hf hfac q hU hq' ⟨n1, n2, n3⟩ ⟨p1, p2, p3⟩ ab h1 h2 (cq y1 y1q)
          (cq y2 y2q) (hf.2 q y1 y1q y2 y2q p3)
      have sum3 : (deg G (cl f (some q)) a + deg G (cl f (some q)) b ≤ 3) ∧
          (deg G (cl f (some q)) a + deg G (cl f (some q)) b = 3 →
            ∀ y ∈ cl f (some q), G.Adj a y ∨ G.Adj b y) := by
        have p : ∀ v ∈ cl f (some q), (if G.Adj a v then 1 else 0)
            + (if G.Adj b v then 1 else 0) ≤ 1 := fun v hv => by
          by_cases h1 : G.Adj a v
          · have h2 : ¬ G.Adj b v := one v hv h1
            simp [h1, h2]
          · simp [h1]; split_ifs <;> omega
        have p1 := p z hz
        have p2 := p r rq
        have p3 := p r' r'q
        rw [dg a, dg b]
        refine ⟨by omega, fun e v hv => ?_⟩
        by_contra hn
        rw [not_or] at hn
        rw [hq] at hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with hv | hv | hv <;> rw [hv] at hn <;>
          rw [if_neg hn.1, if_neg hn.2] at e <;> omega
      refine ⟨by omega, fun e => ?_⟩
      have cq : ∀ v ∈ cl f (some q), G.Adj c v := adj_of_deg3 hf (by omega)
      refine ⟨low_of_max fun y hy Hy => ?_, c, by rw [hU]; simp, cq⟩
      have h' := h.swap fc (mem_cl.1 hy) (fun v hv _ => cq v hv) Hy
      have U' : cl (sw f c y) none = {a, b, y} := by
        have hU2 : cl f none = {c, a, b} := by
          rw [hU]; ext v; simp only [mem_insert, mem_singleton]; tauto
        exact sw_U hU2 n2.symm n3.symm (mem_cl.1 hy)
      have ay := ne_of_U hU (a := a) (by simp) (mem_cl.1 hy)
      have by' := ne_of_U hU (a := b) (by simp) (mem_cl.1 hy)
      exact two _ h' a b y U' n1 ay by' ab (sum3.2 (by omega) y hy)
    · have c2 : deg G (cl f (some q)) c = 2 := by rw [dg]; simp [cz, cr, cr']
      have eq : deg G (cl f (some q)) a + deg G (cl f (some q)) b ≤ 5 := by
        rw [dg a, dg b]
        split_ifs at nozz ⊢ <;> omega
      refine ⟨by omega, fun e => ?_⟩
      have five : deg G (cl f (some q)) a + deg G (cl f (some q)) b = 5 := by omega
      -- name the endpoint seeing `z`
      obtain ⟨d, d', hU2, md, d1, d2, dd', dz, Hd, Hd'⟩ : ∃ d d', cl f none = {d, d', c} ∧
          d' ≠ c ∧ d ≠ c ∧ d ≠ d' ∧ G.Adj d d' ∧ G.Adj d z ∧ 3 ≤ deg G (cl f (some q)) d
          ∧ 2 ≤ deg G (cl f (some q)) d' := by
        have l1 : (if G.Adj a r then 1 else 0) ≤ 1 := by split_ifs <;> omega
        by_cases h1 : G.Adj a z
        · have h2 : ¬ G.Adj b z := noz h1
          have ea := dg a
          have eb := dg b
          rw [if_pos h1] at ea
          rw [if_neg h2] at eb
          exact ⟨a, b, hU, n3, n2, n1, ab, h1, by split_ifs at ea eb <;> omega,
            by split_ifs at ea eb <;> omega⟩
        · have h2 : G.Adj b z := by
            by_contra h2
            have ea := dg a
            have eb := dg b
            rw [if_neg h1] at ea
            rw [if_neg h2] at eb
            split_ifs at ea eb <;> omega
          have ea := dg a
          have eb := dg b
          rw [if_neg h1] at ea
          rw [if_pos h2] at eb
          refine ⟨b, a, by rw [hU]; exact Finset.insert_comm _ _ _, n2, n3, n1.symm, ab.symm, h2,
            by split_ifs at ea eb <;> omega, by split_ifs at ea eb <;> omega⟩
      have Nd := adj_of_deg3 hf Hd
      have fd : f d = none := mem_cl.1 (hU2 ▸ by simp)
      have Hdd := h.high d (by rw [hU2]; simp)
      have Hdd' := h.high d' (by rw [hU2]; simp)
      refine ⟨low_of_max fun y hy Hy => ?_, d, by rw [hU2]; simp, Nd⟩
      have yc : y = z ∨ y = r ∨ y = r' := by
        rw [hq] at hy; simpa only [mem_insert, mem_singleton] using hy
      by_cases yz : y = z
      · subst yz
        have h' := h.swap fc (mem_cl.1 hy) Nc Hy
        have hU3 : cl f none = {c, d, d'} := by
          rw [hU2]; ext v; simp only [mem_insert, mem_singleton]; tauto
        have U' := sw_U hU3 d1.symm md.symm (mem_cl.1 hy)
        exact two _ h' d d' y U' d2 (ne_of_U hU2 (by simp) (mem_cl.1 hy))
          (ne_of_U hU2 (by simp) (mem_cl.1 hy)) dd' (Or.inl dz)
      · have h' := h.swap fd (mem_cl.1 hy) (fun v hv _ => Nd v hv) Hy
        have U' := sw_U hU2 d2 d1 (mem_cl.1 hy)
        -- `y ∈ {r, r'}` is seen by `c` and by `d'`
        have cy : G.Adj c y := Nc y hy yz
        have d'y : G.Adj d' y := by
          by_contra hn
          have : G.Adj d' z := by
            by_contra hz'
            have e' := dg d'
            rw [if_neg hz'] at e'
            rcases yc.resolve_left yz with h1 | h1 <;> rw [h1] at hn <;>
              rw [if_neg hn] at e' <;> split_ifs at e' <;> omega
          have zz : (if G.Adj d z then 1 else 0) + (if G.Adj d' z then 1 else 0) = 2 := by
            simp [dz, this]
          have : (d = a ∧ d' = b) ∨ (d = b ∧ d' = a) := by
            have m1' : d ∈ cl f none := by rw [hU2]; simp
            have m2' : d' ∈ cl f none := by rw [hU2]; simp
            rw [hU] at m1' m2'
            simp only [mem_insert, mem_singleton] at m1' m2'
            rcases m1' with x | x | x
            · rcases m2' with y' | y' | y'
              · exact absurd (x.trans y'.symm) d2
              · exact Or.inl ⟨x, y'⟩
              · exact absurd y' md
            · rcases m2' with y' | y' | y'
              · exact Or.inr ⟨x, y'⟩
              · exact absurd (x.trans y'.symm) d2
              · exact absurd y' md
            · exact absurd x d1
          rcases this with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [x1, x2] at zz <;> omega
        exact two _ h' d' y c (by
            rw [U']; ext v; simp only [mem_insert, mem_singleton]; tauto)
          (ne_of_U hU2 (by simp) (mem_cl.1 hy)) md (ne_of_U hU2 (a := c) (by simp)
            (mem_cl.1 hy)).symm d'y (Or.inr cy.symm)
  -- some tile attains weight 9
  obtain ⟨R, hR⟩ : ∃ R, deg G (cl f (some R)) a + deg G (cl f (some R)) b
      + 2 * deg G (cl f (some R)) c = 9 := by
    by_contra hc
    have le : ∑ q, (deg G (cl f (some q)) a + deg G (cl f (some q)) b
        + 2 * deg G (cl f (some q)) c) ≤ ∑ _q : ι, 8 :=
      sum_le_sum fun q _ => by
        have := (key q).1
        have : _ ≠ 9 := fun e => hc ⟨q, e⟩
        omega
    rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum] at le
    have ea : deg G (cl f none) a = 1 := by
      rw [hU, deg_three n1 n2 n3]; simp [ab, ac]
    have eb : deg G (cl f none) b = 1 := by
      rw [hU, deg_three n1 n2 n3]; simp [ab.symm, bc]
    have ec : deg G (cl f none) c = 0 := by
      have ca : ¬ G.Adj c a := fun h => ac h.symm
      have cb : ¬ G.Adj c b := fun h => bc h.symm
      rw [hU, deg_three n1 n2 n3]; simp [ca, cb]
    have da := deg_sum (G := G) f a
    have db := deg_sum (G := G) f b
    have dc := deg_sum (G := G) f c
    omega
  obtain ⟨low, u, hu, N⟩ := (key R).2 hR
  exact ⟨f, h, R, low, u, hu, N⟩

end LiZhang
end CliqueFactors

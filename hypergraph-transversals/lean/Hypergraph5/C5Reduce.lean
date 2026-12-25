import Hypergraph5.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Reducibility lemmas for `c₅ = 3/16`

Case results of the `c₅` program. The weight is `W_u(H) = Σ_v a(d v) + 3 |E|` with `a 0 = 0`,
`a 1 = 25/9`, `a 2 = 26/9` and `a d = 3` for `d ≥ 3`; everything here is written in ninths, so
`W9 = 9 W_u` and `16 |Y|` becomes `144 |Y|`. `Q` is the set of vertices of degree 4.

None of this proves `c₅ = 3/16`: the cases `L = 2`, `L = 3` and (b) are open.
-/

namespace Hypergraph

open Finset

variable {H : Hypergraph}

/-! ## Weight, deletion and the gain formula -/

/-- nine times the vertex weight -/
def a9 : ℕ → ℕ
  | 0 => 0
  | 1 => 25
  | 2 => 26
  | _ => 27

theorem a9_mono : Monotone a9 := by
  refine monotone_nat_of_le_succ fun n => ?_
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | _ + 3 => exact le_rfl

theorem a9_le (d : ℕ) : a9 d ≤ 27 :=
  match d with
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | _ + 3 => le_rfl

/-- nine times `W_u` -/
def W9 (H : Hypergraph) : ℕ := (∑ v ∈ H.V, a9 (H.deg v)) + 27 * H.E.card

/-- `H − Y`: delete the vertices of `Y` and all edges meeting `Y` -/
def del (H : Hypergraph) (Y : Finset ℕ) : Hypergraph where
  V := H.V \ Y
  E := H.E.filter fun e => Disjoint e Y
  subset e he x hx := by
    rw [mem_filter] at he
    exact mem_sdiff.2 ⟨H.subset e he.1 hx, disjoint_left.1 he.2 hx⟩
  uniform e he := H.uniform e (mem_filter.1 he).1

/-- the edges meeting `Y` -/
def EY (H : Hypergraph) (Y : Finset ℕ) : Finset (Finset ℕ) := H.E.filter fun e => ¬ Disjoint e Y

/-- `ρ(Y) = Σ (|e ∩ Y| − 1)` over the edges meeting `Y` -/
def rho (H : Hypergraph) (Y : Finset ℕ) : ℕ := ∑ e ∈ H.EY Y, ((e ∩ Y).card - 1)

/-- nine times `margin(Y) = W_u(H) − W_u(H − Y) − 16 |Y|` -/
def margin9 (H : Hypergraph) (Y : Finset ℕ) : ℤ := (H.W9 : ℤ) - (H.del Y).W9 - 144 * Y.card

theorem deg_del_le (Y : Finset ℕ) (w : ℕ) : (H.del Y).deg w ≤ H.deg w :=
  card_le_card (filter_subset_filter _ (filter_subset _ _))

theorem card_E_del (Y : Finset ℕ) : (H.del Y).E.card + (H.EY Y).card = H.E.card :=
  card_filter_add_card_filter_not _

/-- **Lemma 1** (gain formula). -/
theorem gain_formula {Y : Finset ℕ} (hY : Y ⊆ H.V) :
    (H.W9 : ℤ) - (H.del Y).W9 = (∑ y ∈ Y, (a9 (H.deg y) : ℤ)) + 27 * (H.EY Y).card
      + ∑ w ∈ H.V \ Y, ((a9 (H.deg w) : ℤ) - a9 ((H.del Y).deg w)) := by
  have h1 := sum_sdiff (f := fun v => (a9 (H.deg v) : ℤ)) hY
  have h2 := card_E_del (H := H) Y
  have h3 : (H.del Y).V = H.V \ Y := rfl
  unfold W9
  rw [h3, sum_sub_distrib, ← h2]
  push_cast
  linarith

theorem sum_deg_Y (Y : Finset ℕ) : ∑ y ∈ Y, H.deg y = (H.EY Y).card + H.rho Y := by
  have h1 : ∑ y ∈ Y, H.deg y = ∑ e ∈ H.E, (e ∩ Y).card := by
    unfold deg
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v (e : Finset ℕ) => v ∈ e)
      (s := Y) (t := H.E)).trans (sum_congr rfl fun e _ => ?_)
    rw [bipartiteBelow, filter_mem_eq_inter, inter_comm]
  have h2 : ∑ e ∈ H.E, (e ∩ Y).card = ∑ e ∈ H.EY Y, (e ∩ Y).card := by
    refine (sum_subset (filter_subset _ _) fun e he hn => ?_).symm
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    by_contra h
    exact hn (mem_filter.2 ⟨he, h⟩)
  rw [h1, h2, rho, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have : 0 < (e ∩ Y).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 (mem_filter.1 he).2)
  omega

/-- **Lemma 19** (weighted isolation). -/
theorem weighted_isolation {Y I : Finset ℕ} (hY : Y ⊆ H.V) (hI : I ⊆ H.V) (hd : Disjoint I Y)
    (hm : ∀ x ∈ I, ∀ e ∈ H.E, x ∈ e → ¬ Disjoint e Y) :
    (∑ x ∈ I, (a9 (H.deg x) : ℤ)) - (∑ y ∈ Y, (144 - (a9 (H.deg y) : ℤ) - 27 * H.deg y))
      - 27 * H.rho Y ≤ H.margin9 Y := by
  have h1 := gain_formula (H := H) hY
  have h2 : ∑ x ∈ I, (a9 (H.deg x) : ℤ)
      ≤ ∑ w ∈ H.V \ Y, ((a9 (H.deg w) : ℤ) - a9 ((H.del Y).deg w)) := by
    have h0 : ∀ x ∈ I, (H.del Y).deg x = 0 := by
      intro x hx
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hxe => ?_)
      obtain ⟨he, hdis⟩ := mem_filter.1 he
      exact hm x hx e he hxe hdis
    refine le_trans (sum_le_sum (g := fun w => (a9 (H.deg w) : ℤ) - a9 ((H.del Y).deg w))
      fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun w _ _ => ?_)
    · rw [h0 x hx]; simp [a9]
    · exact mem_sdiff.2 ⟨hI hx, disjoint_left.1 hd hx⟩
    · have := a9_mono (deg_del_le (H := H) Y w)
      omega
  have h3 : ∑ y ∈ Y, (H.deg y : ℤ) = (H.EY Y).card + H.rho Y := by
    exact_mod_cast sum_deg_Y (H := H) Y
  unfold margin9
  rw [h1]
  generalize ∑ w ∈ H.V \ Y, ((a9 (H.deg w) : ℤ) - a9 ((H.del Y).deg w)) = R at h2 ⊢
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [h3]
  linarith

/-! ## Strongly independent sets and the isolation lemma -/

/-- no edge contains two vertices of `Y` -/
def SI (H : Hypergraph) (Y : Finset ℕ) : Prop := ∀ e ∈ H.E, (e ∩ Y).card ≤ 1

theorem rho_eq_zero {Y : Finset ℕ} (h : H.SI Y) : H.rho Y = 0 :=
  sum_eq_zero fun e he => by have := h e (mem_filter.1 he).1; omega

theorem mem_V_of_deg {v : ℕ} (h : H.deg v ≠ 0) : v ∈ H.V := by
  obtain ⟨e, he⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  rw [mem_filter] at he
  exact H.subset e he.1 he.2

/-- **Lemma 5** (isolation lemma). -/
theorem isolation {Y I : Finset ℕ} (hQ : ∀ y ∈ Y, H.deg y = 4) (hsi : H.SI Y)
    (hI : ∀ x ∈ I, H.deg x = 3 ∨ H.deg x = 4) (hd : Disjoint I Y)
    (hm : ∀ x ∈ I, ∀ e ∈ H.E, x ∈ e → ¬ Disjoint e Y) :
    27 * (I.card : ℤ) - 9 * Y.card ≤ H.margin9 Y := by
  have h := weighted_isolation (H := H) (Y := Y) (I := I)
    (fun y hy => mem_V_of_deg (by rw [hQ y hy]; decide))
    (fun x hx => mem_V_of_deg (by rcases hI x hx with h | h <;> omega)) hd hm
  rw [rho_eq_zero hsi] at h
  have h1 : ∑ x ∈ I, (a9 (H.deg x) : ℤ) = 27 * I.card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rcases hI x hx with h | h <;> rw [h] <;> rfl
  have h2 : ∑ y ∈ Y, (144 - (a9 (H.deg y) : ℤ) - 27 * H.deg y) = 9 * Y.card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [hQ y hy]; rfl
  rw [h1, h2] at h
  simpa using h

/-! ## Reducibility -/

theorem τ_le_del {Y : Finset ℕ} (hY : Y ⊆ H.V) : H.τ ≤ (H.del Y).τ + Y.card := by
  obtain ⟨T, hT, hc⟩ := (H.del Y).exists_minT
  have h : H.IsTransversal (T ∪ Y) := by
    refine ⟨union_subset (hT.1.trans sdiff_subset) hY, fun e he => ?_⟩
    by_cases hd : Disjoint e Y
    · exact (hT.2 e (mem_filter.2 ⟨he, hd⟩)).mono (inter_subset_inter_left subset_union_left)
    · exact (not_disjoint_iff_nonempty_inter.1 hd).mono (inter_subset_inter_left subset_union_right)
  have h1 := τ_le h
  have h2 := card_union_le T Y
  omega

/-- **Lemma 2** (reduction step): a set of nonnegative margin lifts `16 τ ≤ W_u` from `H − Y`. -/
theorem reduce {Y : Finset ℕ} (hY : Y ⊆ H.V) (hm : 0 ≤ H.margin9 Y)
    (h : 144 * (H.del Y).τ ≤ (H.del Y).W9) : 144 * H.τ ≤ H.W9 := by
  have h1 := τ_le_del (H := H) hY
  unfold margin9 at hm
  omega

/-- **Lemma 2.** In a counterexample with the fewest vertices every nonempty set has negative
margin. -/
theorem margin_neg_of_minimal {H : Hypergraph} (hΔ : ∀ v ∈ H.V, H.deg v ≤ 4)
    (hmin : ∀ H' : Hypergraph, H'.V.card < H.V.card → (∀ v ∈ H'.V, H'.deg v ≤ 4) →
      144 * H'.τ ≤ H'.W9)
    (hbad : ¬ 144 * H.τ ≤ H.W9) {Y : Finset ℕ} (hY : Y ⊆ H.V) (hne : Y.Nonempty) :
    H.margin9 Y < 0 := by
  by_contra h
  refine hbad (reduce hY (by omega) (hmin _ ?_ fun v hv => ?_))
  · have h1 := card_sdiff_add_card_eq_card hY
    have h2 := card_pos.2 hne
    change (H.V \ Y).card < H.V.card
    omega
  · exact (deg_del_le Y v).trans (hΔ v (mem_sdiff.1 hv).1)

/-- `16 τ ≤ W_u` implies `16 τ ≤ 3 (n + m)` -/
theorem of_weight_bound (h : 144 * H.τ ≤ H.W9) : 16 * H.τ ≤ 3 * (H.V.card + H.E.card) := by
  have h1 : ∑ v ∈ H.V, a9 (H.deg v) ≤ ∑ _v ∈ H.V, 27 := sum_le_sum fun v _ => a9_le _
  rw [sum_const, smul_eq_mul] at h1
  unfold W9 at h
  omega

/-- a vertex of degree at least 5 has positive margin -/
theorem margin_pos_of_deg_five {v : ℕ} (h : 5 ≤ H.deg v) : 0 < H.margin9 {v} := by
  have hv : v ∈ H.V := mem_V_of_deg (by omega)
  have h1 := weighted_isolation (H := H) (Y := {v}) (I := ∅) (by simpa using hv) (empty_subset _)
    (disjoint_empty_left _) (by simp)
  have h2 : H.rho {v} = 0 := rho_eq_zero fun e _ =>
    (card_le_card inter_subset_right).trans (card_singleton v).le
  have h3 : a9 (H.deg v) = 27 := by
    obtain ⟨k, hk⟩ : ∃ k, H.deg v = k + 3 := ⟨H.deg v - 3, by omega⟩
    rw [hk]; rfl
  rw [h2] at h1
  simp only [sum_empty, sum_singleton, h3] at h1
  push_cast at h1
  omega

/-! ## Cycles on `Q` -/

/-- some edge contains both -/
def Ad (H : Hypergraph) (a b : ℕ) : Prop := ∃ e ∈ H.E, a ∈ e ∧ b ∈ e

instance : DecidableRel H.Ad := fun a b => by unfold Ad; infer_instance

theorem Ad.symm {a b : ℕ} (h : H.Ad a b) : H.Ad b a := by
  obtain ⟨e, he, ha, hb⟩ := h
  exact ⟨e, he, hb, ha⟩

/-- `{a, b}` is a `Q`-2-cycle -/
def Two (H : Hypergraph) (a b : ℕ) : Prop :=
  a ≠ b ∧ H.deg a = 4 ∧ H.deg b = 4 ∧
    ∃ e ∈ H.E, ∃ f ∈ H.E, e ≠ f ∧ a ∈ e ∧ b ∈ e ∧ a ∈ f ∧ b ∈ f

/-- there is no `Q`-2-cycle: two vertices of `Q` share at most one edge -/
def NoTwo (H : Hypergraph) : Prop := ∀ a b, ¬ H.Two a b

/-- a `Q`-triangle with its vertices and edges -/
structure Tri (H : Hypergraph) (a b c : ℕ) (f g h : Finset ℕ) : Prop where
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  qa : H.deg a = 4
  qb : H.deg b = 4
  qc : H.deg c = 4
  fE : f ∈ H.E
  gE : g ∈ H.E
  hE : h ∈ H.E
  fg : f ≠ g
  gh : g ≠ h
  hf : h ≠ f
  af : a ∈ f
  bf : b ∈ f
  bg : b ∈ g
  cg : c ∈ g
  ch : c ∈ h
  ah : a ∈ h

theorem Tri.rotate {a b c : ℕ} {f g h : Finset ℕ} (t : H.Tri a b c f g h) :
    H.Tri b c a g h f :=
  ⟨t.bc, t.ca, t.ab, t.qb, t.qc, t.qa, t.gE, t.hE, t.fE, t.gh, t.hf, t.fg,
    t.bg, t.cg, t.ch, t.ah, t.af, t.bf⟩

def IsTri (H : Hypergraph) (a b c : ℕ) : Prop := ∃ f g h, H.Tri a b c f g h

/-- `w` lies on a `Q`-triangle -/
def OnTri (H : Hypergraph) (w : ℕ) : Prop := ∃ b c, H.IsTri w b c

theorem IsTri.rotate {a b c : ℕ} (h : H.IsTri a b c) : H.IsTri b c a := by
  obtain ⟨f, g, k, t⟩ := h
  exact ⟨g, k, f, t.rotate⟩

theorem NoTwo.eq (hl : H.NoTwo) {a b : ℕ} (hab : a ≠ b) (qa : H.deg a = 4) (qb : H.deg b = 4)
    {e f : Finset ℕ} (he : e ∈ H.E) (hf : f ∈ H.E) (ae : a ∈ e) (be : b ∈ e) (af : a ∈ f)
    (bf : b ∈ f) : e = f := by
  by_contra h
  exact hl a b ⟨hab, qa, qb, e, he, f, hf, h, ae, be, af, bf⟩

/-- two adjacent vertices on distinct edges at `x` close a triangle through `x` -/
theorem apex_tri (hl : H.NoTwo) {x a b : ℕ} {p q : Finset ℕ} (qx : H.deg x = 4)
    (qa : H.deg a = 4) (qb : H.deg b = 4) (hp : p ∈ H.E) (hq : q ∈ H.E) (hpq : p ≠ q)
    (xp : x ∈ p) (xq : x ∈ q) (ap : a ∈ p) (bq : b ∈ q) (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b)
    (h : H.Ad a b) : H.IsTri a b x := by
  obtain ⟨k, hk, ak, bk⟩ := h
  have kp : k ≠ p := by
    rintro rfl
    exact hpq (hl.eq bx qb qx hk hq bk xp bq xq)
  have kq : k ≠ q := by
    rintro rfl
    exact hpq (hl.eq ax qa qx hp hk ap xp ak xq)
  exact ⟨k, q, p, ab, bx, ax.symm, qa, qb, qx, hk, hq, hp, kq, hpq.symm, kp.symm,
    ak, bk, bq, xq, xp, ap⟩

/-- two vertices of an edge `g`, both adjacent to `o ∉ g`, close a triangle -/
theorem fork_tri (hl : H.NoTwo) {o a b : ℕ} {g : Finset ℕ} (qo : H.deg o = 4)
    (qa : H.deg a = 4) (qb : H.deg b = 4) (hg : g ∈ H.E) (og : o ∉ g) (ag : a ∈ g) (bg : b ∈ g)
    (ab : a ≠ b) (ha : H.Ad o a) (hb : H.Ad o b) : H.IsTri o a b := by
  obtain ⟨p, hp, op, ap⟩ := ha
  obtain ⟨q, hq, oq, bq⟩ := hb
  have pg : p ≠ g := fun h => og (h ▸ op)
  have qg : q ≠ g := fun h => og (h ▸ oq)
  have pq : p ≠ q := by
    rintro rfl
    exact pg (hl.eq ab qa qb hp hg ap bq ag bg)
  have oa : o ≠ a := fun h => og (h ▸ ag)
  have ob : o ≠ b := fun h => og (h ▸ bg)
  exact ⟨p, g, q, oa, ab, ob.symm, qo, qa, qb, hp, hg, hq, pg, qg.symm, pq.symm,
    op, ap, ag, bg, bq, oq⟩

/-- **Lemma 7** (blocking lemma). -/
theorem blocking (hl : H.NoTwo) (hno : ∀ w, ¬ H.OnTri w) {o c c' : ℕ} {g : Finset ℕ}
    (qo : H.deg o = 4) (hg : g ∈ H.E) (og : o ∉ g) (cg : c ∈ g) (c'g : c' ∈ g)
    (qc : H.deg c = 4) (qc' : H.deg c' = 4) (h : H.Ad o c) (h' : H.Ad o c') : c = c' := by
  by_contra hne
  exact hno o ⟨c, c', fork_tri hl qo qc qc' hg og cg c'g hne h h'⟩

/-- at most two vertices of a triangle lie in one edge -/
theorem tri_not_in_edge (hl : H.NoTwo) {a b c : ℕ} (t : H.IsTri a b c) {e : Finset ℕ}
    (he : e ∈ H.E) (ae : a ∈ e) (be : b ∈ e) (ce : c ∈ e) : False := by
  obtain ⟨f, g, h, t⟩ := t
  have h1 := hl.eq t.ab t.qa t.qb t.fE he t.af t.bf ae be
  have h2 := hl.eq t.bc t.qb t.qc t.gE he t.bg t.cg be ce
  exact t.fg (h1.trans h2.symm)

/-! ## Assembling a strongly independent set -/

theorem si_empty : H.SI ∅ := fun e _ => by simp

theorem si_insert {a : ℕ} {Y : Finset ℕ} (h : H.SI Y) (ha : ∀ y ∈ Y, a ≠ y → ¬ H.Ad a y) :
    H.SI (insert a Y) := by
  intro e he
  by_cases hae : a ∈ e
  · rw [inter_insert_of_mem hae]
    refine card_le_one.2 fun x hx y hy => ?_
    have key : ∀ z ∈ insert a (e ∩ Y), z = a := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · rfl
      obtain ⟨ze, zY⟩ := mem_inter.1 hz
      by_contra hne
      exact ha z zY (Ne.symm hne) ⟨e, he, hae, ze⟩
    rw [key x hx, key y hy]
  · rw [inter_insert_of_notMem hae]
    exact h e he

theorem si_not_ad {Y : Finset ℕ} (h : H.SI Y) {a b : ℕ} (ha : a ∈ Y) (hb : b ∈ Y) (hab : a ≠ b) :
    ¬ H.Ad a b := by
  rintro ⟨e, he, ae, be⟩
  exact hab (card_le_one.1 (h e he) a (mem_inter.2 ⟨ae, ha⟩) b (mem_inter.2 ⟨be, hb⟩))

/-- the common last step: `Y` isolates the two vertices `x, y` -/
theorem isolate_two {Y : Finset ℕ} {x y : ℕ} (hxy : x ≠ y) (qx : H.deg x = 4) (qy : H.deg y = 4)
    (hQ : ∀ w ∈ Y, H.deg w = 4) (hsi : H.SI Y) (xY : x ∉ Y) (yY : y ∉ Y)
    (hm : ∀ e ∈ H.E, x ∈ e ∨ y ∈ e → ¬ Disjoint e Y) (hc : Y.card ≤ 6) : 0 ≤ H.margin9 Y := by
  have h := isolation (H := H) (Y := Y) (I := {x, y}) hQ hsi
    (by simp only [mem_insert, mem_singleton]; rintro w (rfl | rfl) <;> exact Or.inr ‹_›)
    (by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨xY, yY⟩)
    (by
      simp only [mem_insert, mem_singleton]
      rintro w (rfl | rfl) e he hw
      · exact hm e he (Or.inl hw)
      · exact hm e he (Or.inr hw))
  rw [card_pair hxy] at h
  omega

/-- the four edges at a vertex of degree 4 -/
theorem edges_at {x : ℕ} {a b c d : Finset ℕ} (qx : H.deg x = 4) (ha : a ∈ H.E) (hb : b ∈ H.E)
    (hc : c ∈ H.E) (hd : d ∈ H.E) (xa : x ∈ a) (xb : x ∈ b) (xc : x ∈ c) (xd : x ∈ d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {e : Finset ℕ} (he : e ∈ H.E) (xe : x ∈ e) : e = a ∨ e = b ∨ e = c ∨ e = d := by
  have hsub : ({a, b, c, d} : Finset (Finset ℕ)) ⊆ H.E.filter fun e => x ∈ e := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
    exact ⟨⟨ha, xa⟩, ⟨hb, xb⟩, ⟨hc, xc⟩, ⟨hd, xd⟩⟩
  have h4 : ({a, b, c, d} : Finset (Finset ℕ)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using cd
    · simp [bc, bd]
    · simp [ab, ac, ad]
  have heq := eq_of_subset_of_card_le hsub (by rw [h4]; exact qx.le)
  have : e ∈ H.E.filter fun e => x ∈ e := mem_filter.2 ⟨he, xe⟩
  rw [← heq] at this
  simpa using this

theorem two_more {x : ℕ} {a b : Finset ℕ} (qx : H.deg x = 4) (ha : a ∈ H.E) (hb : b ∈ H.E)
    (xa : x ∈ a) (xb : x ∈ b) (ab : a ≠ b) :
    ∃ c ∈ H.E, ∃ d ∈ H.E, x ∈ c ∧ x ∈ d ∧ c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
  set S := H.E.filter fun e => x ∈ e with hS
  have hS4 : S.card = 4 := qx
  have haS : a ∈ S := mem_filter.2 ⟨ha, xa⟩
  have hbS : b ∈ S.erase a := mem_erase.2 ⟨ab.symm, mem_filter.2 ⟨hb, xb⟩⟩
  have h2 : ((S.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hbS, card_erase_of_mem haS, hS4]
  obtain ⟨c, d, cd, hcd⟩ := card_eq_two.1 h2
  have hc : c ∈ (S.erase a).erase b := hcd ▸ mem_insert_self _ _
  have hd : d ∈ (S.erase a).erase b := hcd ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_erase, hS, mem_filter] at hc hd
  exact ⟨c, hc.2.2.1, d, hd.2.2.1, hc.2.2.2, hd.2.2.2, cd, hc.2.1, hc.1, hd.2.1, hd.1⟩

/-! ## The triangle case `L = 3` -/

/-- a triangle `x₁ x₂ x₃` with the two further edges at `x₂` and at `x₃` -/
structure Frame (H : Hypergraph) (x1 x2 x3 : ℕ) (f1 f2 f3 g2 g2' g3 g3' : Finset ℕ) : Prop where
  tri : H.Tri x1 x2 x3 f1 f2 f3
  g2E : g2 ∈ H.E
  g2'E : g2' ∈ H.E
  g3E : g3 ∈ H.E
  g3'E : g3' ∈ H.E
  xg2 : x2 ∈ g2
  xg2' : x2 ∈ g2'
  xg3 : x3 ∈ g3
  xg3' : x3 ∈ g3'
  n2 : g2 ≠ g2'
  n21 : g2 ≠ f1
  n22 : g2 ≠ f2
  n2'1 : g2' ≠ f1
  n2'2 : g2' ≠ f2
  n3 : g3 ≠ g3'
  n32 : g3 ≠ f2
  n33 : g3 ≠ f3
  n3'2 : g3' ≠ f2
  n3'3 : g3' ≠ f3

section Frame

variable {x1 x2 x3 : ℕ} {f1 f2 f3 g2 g2' g3 g3' : Finset ℕ}

/-- a vertex of a further edge at `x₃` is not on the triangle -/
theorem Frame.not_T3 (F : H.Frame x1 x2 x3 f1 f2 f3 g2 g2' g3 g3') (hl : H.NoTwo)
    {e : Finset ℕ} (he : e ∈ H.E) (x3e : x3 ∈ e) (n2 : e ≠ f2) (n3 : e ≠ f3) {w : ℕ}
    (we : w ∈ e) (w3 : w ≠ x3) : w ≠ x1 ∧ w ≠ x2 := by
  have t := F.tri
  constructor
  · rintro rfl
    exact n3 (hl.eq w3 t.qa t.qc he t.hE we x3e t.ah t.ch)
  · rintro rfl
    exact n2 (hl.eq w3 t.qb t.qc he t.gE we x3e t.bg t.cg)

theorem Frame.not_T2 (F : H.Frame x1 x2 x3 f1 f2 f3 g2 g2' g3 g3') (hl : H.NoTwo)
    {e : Finset ℕ} (he : e ∈ H.E) (x2e : x2 ∈ e) (n1 : e ≠ f1) (n2 : e ≠ f2) {w : ℕ}
    (we : w ∈ e) (w2 : w ≠ x2) : w ≠ x1 ∧ w ≠ x3 := by
  have t := F.tri
  constructor
  · rintro rfl
    exact n1 (hl.eq w2 t.qa t.qb he t.fE we x2e t.af t.bf)
  · rintro rfl
    exact n2 (hl.eq w2 t.qc t.qb he t.gE we x2e t.cg t.bg)

/-- the set `{x₁, z, d, d', c, c'}` -/
theorem Frame.finish (F : H.Frame x1 x2 x3 f1 f2 f3 g2 g2' g3 g3') {z d d' c c' : ℕ}
    (zf : z ∈ f2) (dg : d ∈ g3) (d'g : d' ∈ g3') (cg : c ∈ g2) (c'g : c' ∈ g2')
    (qz : H.deg z = 4) (qd : H.deg d = 4) (qd' : H.deg d' = 4) (qc : H.deg c = 4)
    (qc' : H.deg c' = 4)
    (hsi : H.SI {c', c, d', d, z, x1}) (x2Y : x2 ∉ ({c', c, d', d, z, x1} : Finset ℕ))
    (x3Y : x3 ∉ ({c', c, d', d, z, x1} : Finset ℕ)) :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, H.deg y = 4) ∧ H.SI Y ∧
      (∀ e ∈ H.E, x2 ∈ e ∨ x3 ∈ e → ¬ Disjoint e Y) ∧ Y.card ≤ 6 ∧ 0 ≤ H.margin9 Y := by
  have t := F.tri
  set Y : Finset ℕ := {c', c, d', d, z, x1} with hY
  have hQ : ∀ y ∈ Y, H.deg y = 4 := by
    simp only [hY, mem_insert, mem_singleton]
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [qc', qc, qd', qd, qz, t.qa]
  have hit : ∀ e : Finset ℕ, ∀ w ∈ Y, w ∈ e → ¬ Disjoint e Y :=
    fun e w hw we h => disjoint_left.1 h we hw
  have hm : ∀ e ∈ H.E, x2 ∈ e ∨ x3 ∈ e → ¬ Disjoint e Y := by
    rintro e he (h | h)
    · rcases edges_at t.qb t.fE t.gE F.g2E F.g2'E t.bf t.bg F.xg2 F.xg2' t.fg F.n21.symm
        F.n2'1.symm F.n22.symm F.n2'2.symm F.n2 he h with rfl | rfl | rfl | rfl
      · exact hit _ x1 (by simp [hY]) t.af
      · exact hit _ z (by simp [hY]) zf
      · exact hit _ c (by simp [hY]) cg
      · exact hit _ c' (by simp [hY]) c'g
    · rcases edges_at t.qc t.gE t.hE F.g3E F.g3'E t.cg t.ch F.xg3 F.xg3' t.gh F.n32.symm
        F.n3'2.symm F.n33.symm F.n3'3.symm F.n3 he h with rfl | rfl | rfl | rfl
      · exact hit _ z (by simp [hY]) zf
      · exact hit _ x1 (by simp [hY]) t.ah
      · exact hit _ d (by simp [hY]) dg
      · exact hit _ d' (by simp [hY]) d'g
  have hc : Y.card ≤ 6 := by
    rw [hY]
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (card_insert_le _ _) (by simp)
  exact ⟨Y, hQ, hsi, hm, hc, isolate_two t.bc t.qb t.qc hQ hsi x2Y x3Y hm hc⟩

end Frame

/-- **Theorem 16** (`L = 3`, avoiding triangle vertices). `Z` is the set of vertices outside the
triangle which lie on some `Q`-triangle. -/
theorem theorem16 (hl : H.NoTwo) {x1 x2 x3 : ℕ} {f1 f2 f3 g2 g2' g3 g3' : Finset ℕ}
    (F : H.Frame x1 x2 x3 f1 f2 f3 g2 g2' g3 g3') (Z : ℕ → Prop)
    (hZ : ∀ w, Z w ↔ w ≠ x1 ∧ w ≠ x2 ∧ w ≠ x3 ∧ H.OnTri w)
    (hz : ∃ z ∈ f2, H.deg z = 4 ∧ ¬ Z z ∧ z ≠ x1 ∧ z ≠ x2 ∧ z ≠ x3)
    (hd : ∃ d ∈ g3, H.deg d = 4 ∧ ¬ Z d ∧ d ≠ x3)
    (hd' : ∃ d ∈ g3', H.deg d = 4 ∧ ¬ Z d ∧ d ≠ x3)
    (hc : ∃ S ⊆ g2, 3 ≤ S.card ∧ ∀ c ∈ S, H.deg c = 4 ∧ ¬ Z c ∧ c ≠ x2)
    (hc' : ∃ S ⊆ g2', 3 ≤ S.card ∧ ∀ c ∈ S, H.deg c = 4 ∧ ¬ Z c ∧ c ≠ x2) :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, H.deg y = 4) ∧ H.SI Y ∧
      (∀ e ∈ H.E, x2 ∈ e ∨ x3 ∈ e → ¬ Disjoint e Y) ∧ Y.card ≤ 6 ∧ 0 ≤ H.margin9 Y := by
  have t := F.tri
  have noT : ∀ w, ¬ Z w → w ≠ x1 → w ≠ x2 → w ≠ x3 → ¬ H.OnTri w :=
    fun w h a b c hw => h ((hZ w).2 ⟨a, b, c, hw⟩)
  obtain ⟨z, zf, qz, hzZ, z1, z2, z3⟩ := hz
  obtain ⟨d, dg, qd, hdZ, d3⟩ := hd
  obtain ⟨d', d'g, qd', hd'Z, d'3⟩ := hd'
  obtain ⟨d1, d2⟩ := F.not_T3 hl F.g3E F.xg3 F.n32 F.n33 dg d3
  obtain ⟨d'1, d'2⟩ := F.not_T3 hl F.g3'E F.xg3' F.n3'2 F.n3'3 d'g d'3
  have nz := noT z hzZ z1 z2 z3
  have nd := noT d hdZ d1 d2 d3
  have nd' := noT d' hd'Z d'1 d'2 d'3
  -- no two of `x₁, z, d, d'` are adjacent
  have x1z : ¬ H.Ad z x1 := fun h => nz ⟨x1, x2, apex_tri hl t.qb qz t.qa t.gE t.fE t.fg.symm
    t.bg t.bf zf t.af z2 t.ab z1 h⟩
  have x1d : ∀ w e, e ∈ H.E → x3 ∈ e → e ≠ f3 → w ∈ e → H.deg w = 4 → w ≠ x3 → w ≠ x1 →
      ¬ H.OnTri w → ¬ H.Ad w x1 := fun w e he x3e n3 we qw w3 w1 nw h =>
    nw ⟨x1, x3, apex_tri hl t.qc qw t.qa he t.hE n3 x3e t.ch we t.ah w3 t.ca.symm w1 h⟩
  have zd : ∀ w e, e ∈ H.E → x3 ∈ e → e ≠ f2 → w ∈ e → H.deg w = 4 → w ≠ x3 → w ≠ z →
      ¬ H.OnTri w → ¬ H.Ad w z := fun w e he x3e n2 we qw w3 wz nw h =>
    nw ⟨z, x3, apex_tri hl t.qc qw qz he t.gE n2 x3e t.cg we zf w3 z3 wz h⟩
  have dd : d ≠ d' → ¬ H.Ad d' d := fun hne h => nd' ⟨d, x3, apex_tri hl t.qc qd' qd F.g3'E F.g3E
    F.n3.symm F.xg3' F.xg3 d'g dg d'3 d3 hne.symm h⟩
  -- choosing `c` in a further edge at `x₂`
  have choose_c : ∀ g : Finset ℕ, g ∈ H.E → x2 ∈ g → g ≠ f1 → g ≠ f2 →
      (∃ S ⊆ g, 3 ≤ S.card ∧ ∀ c ∈ S, H.deg c = 4 ∧ ¬ Z c ∧ c ≠ x2) →
      ∃ c ∈ g, H.deg c = 4 ∧ c ≠ x2 ∧ c ≠ x1 ∧ c ≠ x3 ∧ ¬ H.OnTri c ∧
        (c ≠ d → ¬ H.Ad c d) ∧ (c ≠ d' → ¬ H.Ad c d') := by
    intro g gE x2g n1 n2 ⟨S, hSg, hS3, hS⟩
    have props : ∀ c ∈ g, H.deg c = 4 → ¬ Z c → c ≠ x2 → c ≠ x1 ∧ c ≠ x3 ∧ ¬ H.OnTri c := by
      intro c cg _ hcZ c2
      obtain ⟨c1, c3⟩ := F.not_T2 hl gE x2g n1 n2 cg c2
      exact ⟨c1, c3, noT c hcZ c1 c2 c3⟩
    by_cases hdg : d ∈ g
    · obtain ⟨c1, c3, nc⟩ := props d hdg qd hdZ d2
      exact ⟨d, hdg, qd, d2, c1, c3, nc, fun h => absurd rfl h, fun h a => dd h a.symm⟩
    by_cases hd'g : d' ∈ g
    · obtain ⟨c1, c3, nc⟩ := props d' hd'g qd' hd'Z d'2
      exact ⟨d', hd'g, qd', d'2, c1, c3, nc, fun h a => dd h.symm a, fun h => absurd rfl h⟩
    have one : ∀ o, H.deg o = 4 → o ∉ g → ¬ H.OnTri o →
        (S.filter fun c => H.Ad o c).card ≤ 1 := by
      intro o qo og no
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨aS, ha⟩ := mem_filter.1 ha
      obtain ⟨bS, hb⟩ := mem_filter.1 hb
      by_contra hne
      exact no ⟨a, b, fork_tri hl qo (hS a aS).1 (hS b bS).1 gE og (hSg aS) (hSg bS) hne ha hb⟩
    classical
    obtain ⟨c, hcS⟩ : (S \ ((S.filter fun c => H.Ad d c) ∪ (S.filter fun c => H.Ad d' c))).Nonempty := by
      refine card_pos.1 ?_
      have h1 := le_card_sdiff ((S.filter fun c => H.Ad d c) ∪ (S.filter fun c => H.Ad d' c)) S
      have h2 := card_union_le (S.filter fun c => H.Ad d c) (S.filter fun c => H.Ad d' c)
      have h3 := one d qd hdg nd
      have h4 := one d' qd' hd'g nd'
      omega
    obtain ⟨cS, hn⟩ := mem_sdiff.1 hcS
    obtain ⟨qc, hcZ, c2⟩ := hS c cS
    obtain ⟨c1, c3, nc⟩ := props c (hSg cS) qc hcZ c2
    refine ⟨c, hSg cS, qc, c2, c1, c3, nc, fun _ a => ?_, fun _ a => ?_⟩
    · exact hn (mem_union_left _ (mem_filter.2 ⟨cS, a.symm⟩))
    · exact hn (mem_union_right _ (mem_filter.2 ⟨cS, a.symm⟩))
  obtain ⟨c, cg, qc, c2, c1, c3, nc, cd, cd'⟩ := choose_c g2 F.g2E F.xg2 F.n21 F.n22 hc
  obtain ⟨c', c'g, qc', c'2, c'1, c'3, nc', c'd, c'd'⟩ :=
    choose_c g2' F.g2'E F.xg2' F.n2'1 F.n2'2 hc'
  -- `c, c'` against `x₁, z` and each other
  have cx1 : ∀ w g, g ∈ H.E → x2 ∈ g → g ≠ f1 → w ∈ g → H.deg w = 4 → w ≠ x2 → w ≠ x1 →
      ¬ H.OnTri w → ¬ H.Ad w x1 := fun w g gE x2g n1 wg qw w2 w1 nw h =>
    nw ⟨x1, x2, apex_tri hl t.qb qw t.qa gE t.fE n1 x2g t.bf wg t.af w2 t.ab w1 h⟩
  have cz : ∀ w g, g ∈ H.E → x2 ∈ g → g ≠ f2 → w ∈ g → H.deg w = 4 → w ≠ x2 → w ≠ z →
      ¬ H.OnTri w → ¬ H.Ad w z := fun w g gE x2g n2 wg qw w2 wz nw h =>
    nw ⟨z, x2, apex_tri hl t.qb qw qz gE t.gE n2 x2g t.bg wg zf w2 z2 wz h⟩
  have cc : c' ≠ c → ¬ H.Ad c' c := fun hne h => nc' ⟨c, x2, apex_tri hl t.qb qc' qc F.g2'E F.g2E
    F.n2.symm F.xg2' F.xg2 c'g cg c'2 c2 hne h⟩
  have hsi : H.SI {c', c, d', d, z, x1} := by
    refine si_insert (si_insert (si_insert (si_insert (si_insert
      (si_insert si_empty (a := x1) (by simp)) ?_) ?_) ?_) ?_) ?_
    · simp only [insert_empty_eq, mem_singleton]
      rintro y rfl _
      exact x1z
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl) h
      · exact zd d g3 F.g3E F.xg3 F.n32 dg qd d3 h nd
      · exact x1d d g3 F.g3E F.xg3 F.n33 dg qd d3 d1 nd
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl | rfl) h
      · exact dd h.symm
      · exact zd d' g3' F.g3'E F.xg3' F.n3'2 d'g qd' d'3 h nd'
      · exact x1d d' g3' F.g3'E F.xg3' F.n3'3 d'g qd' d'3 d'1 nd'
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl | rfl | rfl) h
      · exact cd' h
      · exact cd h
      · exact cz c g2 F.g2E F.xg2 F.n22 cg qc c2 h nc
      · exact cx1 c g2 F.g2E F.xg2 F.n21 cg qc c2 c1 nc
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl | rfl | rfl | rfl) h
      · exact cc h
      · exact c'd' h
      · exact c'd h
      · exact cz c' g2' F.g2'E F.xg2' F.n2'2 c'g qc' c'2 h nc'
      · exact cx1 c' g2' F.g2'E F.xg2' F.n2'1 c'g qc' c'2 c'1 nc'
  refine F.finish zf dg d'g cg c'g qz qd qd' qc qc' hsi ?_ ?_
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨c'2.symm, c2.symm, d'2.symm, d2.symm, z2.symm, t.ab.symm⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨c'3.symm, c3.symm, d'3.symm, d3.symm, z3.symm, t.ca⟩

/-- the triangle `T` or a neighbour of it -/
def Near (H : Hypergraph) (x1 x2 x3 w : ℕ) : Prop :=
  (w = x1 ∨ w = x2 ∨ w = x3) ∨ H.Ad x1 w ∨ H.Ad x2 w ∨ H.Ad x3 w

/-! ## Theorem 17 -/

/-- `T'` is empty or the vertex set of a `Q`-triangle other than `x₁x₂x₃`, and it is the only
such triangle with a vertex in `T ∪ N(T)` -/
structure OneOther (H : Hypergraph) (x1 x2 x3 : ℕ) (T' : Finset ℕ) : Prop where
  shape : T' = ∅ ∨ ∃ p q r, H.IsTri p q r ∧ T' = {p, q, r}
  ne : T' ≠ {x1, x2, x3}
  only : ∀ a b c, H.IsTri a b c → ({a, b, c} : Finset ℕ) ≠ {x1, x2, x3} →
    (H.Near x1 x2 x3 a ∨ H.Near x1 x2 x3 b ∨ H.Near x1 x2 x3 c) → ({a, b, c} : Finset ℕ) = T'

/-- Theorem 17 for a labelling with `x₁ ∉ T'` -/
theorem theorem17_labelled (hl : H.NoTwo) {x1 x2 x3 : ℕ} {f1 f2 f3 g2 g2' g3 g3' : Finset ℕ}
    (F : H.Frame x1 x2 x3 f1 f2 f3 g2 g2' g3 g3') (hN : ∀ w, H.Near x1 x2 x3 w → H.deg w = 4)
    {T' : Finset ℕ} (hT : H.OneOther x1 x2 x3 T') (x1T : x1 ∉ T') :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, H.deg y = 4) ∧ H.SI Y ∧
      (∀ e ∈ H.E, x2 ∈ e ∨ x3 ∈ e → ¬ Disjoint e Y) ∧ Y.card ≤ 6 ∧ 0 ≤ H.margin9 Y := by
  classical
  have t := F.tri
  have near2 : ∀ g ∈ H.E, x2 ∈ g → ∀ w ∈ g, H.Near x1 x2 x3 w :=
    fun g gE x2g w wg => Or.inr (Or.inr (Or.inl ⟨g, gE, x2g, wg⟩))
  have near3 : ∀ g ∈ H.E, x3 ∈ g → ∀ w ∈ g, H.Near x1 x2 x3 w :=
    fun g gE x3g w wg => Or.inr (Or.inr (Or.inr ⟨g, gE, x3g, wg⟩))
  -- a triangle through a near vertex outside `T` is `T'`, so it has no vertex outside `T'`
  have kill : ∀ a b c, H.IsTri a b c → H.Near x1 x2 x3 a → a ≠ x1 → a ≠ x2 → a ≠ x3 →
      ∀ w ∈ ({a, b, c} : Finset ℕ), w ∉ T' → False := by
    intro a b c h na a1 a2 a3 w hw hwT
    refine hwT (hT.only a b c h (fun heq => ?_) (Or.inl na) ▸ hw)
    have : a ∈ ({x1, x2, x3} : Finset ℕ) := heq ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [a1 h, a2 h, a3 h]
  -- three vertices of one edge cannot all lie in `T'`
  have pick : ∀ e ∈ H.E, ∀ S ⊆ e, 3 ≤ S.card → ∃ w ∈ S, w ∉ T' := by
    intro e he S hSe h3
    by_contra h
    have h : S ⊆ T' := fun w hw => by
      by_contra hn
      exact h ⟨w, hw, hn⟩
    rcases hT.shape with h0 | ⟨p, q, r, hpqr, hT'⟩
    · have := card_le_card h
      rw [h0, card_empty] at this
      omega
    · have hc : T'.card ≤ 3 := by rw [hT']; exact card_le_three
      have heq : S = T' := eq_of_subset_of_card_le h (by omega)
      have mem : ∀ w ∈ ({p, q, r} : Finset ℕ), w ∈ e := fun w hw => hSe (heq ▸ hT' ▸ hw)
      exact tri_not_in_edge hl hpqr he (mem p (by simp)) (mem q (by simp)) (mem r (by simp))
  -- `z`
  have x1f2 : x1 ∉ f2 := fun h =>
    tri_not_in_edge hl ⟨f1, f2, f3, t⟩ t.gE h t.bg t.cg
  obtain ⟨z, zS, zT⟩ := pick f2 t.gE ((f2.erase x2).erase x3)
    ((erase_subset _ _).trans (erase_subset _ _)) (by
      rw [card_erase_of_mem (mem_erase.2 ⟨t.bc.symm, t.cg⟩), card_erase_of_mem t.bg,
        H.uniform f2 t.gE])
  obtain ⟨z3, zS⟩ := mem_erase.1 zS
  obtain ⟨z2, zf⟩ := mem_erase.1 zS
  have z1 : z ≠ x1 := fun h => x1f2 (h ▸ zf)
  have qz := hN z (near2 f2 t.gE t.bg z zf)
  -- `d`, `d'`
  have choose_d : ∀ g ∈ H.E, x3 ∈ g → g ≠ f2 → g ≠ f3 →
      ∃ d ∈ g, d ∉ T' ∧ d ≠ x1 ∧ d ≠ x2 ∧ d ≠ x3 ∧ H.deg d = 4 := by
    intro g gE x3g n2 n3
    obtain ⟨d, dS, dT⟩ := pick g gE (g.erase x3) (erase_subset _ _) (by
      rw [card_erase_of_mem x3g, H.uniform g gE]
      omega)
    obtain ⟨d3, dg⟩ := mem_erase.1 dS
    obtain ⟨d1, d2⟩ := F.not_T3 hl gE x3g n2 n3 dg d3
    exact ⟨d, dg, dT, d1, d2, d3, hN d (near3 g gE x3g d dg)⟩
  obtain ⟨d, dg, dT, d1, d2, d3, qd⟩ := choose_d g3 F.g3E F.xg3 F.n32 F.n33
  obtain ⟨d', d'g, d'T, d'1, d'2, d'3, qd'⟩ := choose_d g3' F.g3'E F.xg3' F.n3'2 F.n3'3
  have nd : H.Near x1 x2 x3 d := near3 g3 F.g3E F.xg3 d dg
  have nd' : H.Near x1 x2 x3 d' := near3 g3' F.g3'E F.xg3' d' d'g
  have nz : H.Near x1 x2 x3 z := near2 f2 t.gE t.bg z zf
  have x1z : ¬ H.Ad z x1 := fun h => kill z x1 x2 (apex_tri hl t.qb qz t.qa t.gE t.fE t.fg.symm
    t.bg t.bf zf t.af z2 t.ab z1 h) nz z1 z2 z3 x1 (by simp) x1T
  have x1d : ∀ w e, e ∈ H.E → x3 ∈ e → e ≠ f3 → w ∈ e → H.deg w = 4 → w ≠ x3 → w ≠ x1 →
      w ≠ x2 → H.Near x1 x2 x3 w → ¬ H.Ad w x1 := fun w e he x3e n3 we qw w3 w1 w2 nw h =>
    kill w x1 x3 (apex_tri hl t.qc qw t.qa he t.hE n3 x3e t.ch we t.ah w3 t.ca.symm w1 h)
      nw w1 w2 w3 x1 (by simp) x1T
  have zd : ∀ w e, e ∈ H.E → x3 ∈ e → e ≠ f2 → w ∈ e → H.deg w = 4 → w ≠ x3 → w ≠ z →
      w ≠ x1 → w ≠ x2 → H.Near x1 x2 x3 w → ¬ H.Ad w z :=
    fun w e he x3e n2 we qw w3 wz w1 w2 nw h =>
      kill w z x3 (apex_tri hl t.qc qw qz he t.gE n2 x3e t.cg we zf w3 z3 wz h)
        nw w1 w2 w3 z (by simp) zT
  have dd : d ≠ d' → ¬ H.Ad d' d := fun hne h => kill d' d x3 (apex_tri hl t.qc qd' qd F.g3'E
    F.g3E F.n3.symm F.xg3' F.xg3 d'g dg d'3 d3 hne.symm h) nd' d'1 d'2 d'3 d (by simp) dT
  -- at most one candidate of `g` shares an edge with `d` (or `d'`)
  have one : ∀ g ∈ H.E, x2 ∈ g → ∀ o, H.deg o = 4 → o ∉ g → o ∉ T' → H.Near x1 x2 x3 o →
      o ≠ x1 → o ≠ x2 → o ≠ x3 → ((g.erase x2).filter fun c => H.Ad o c).card ≤ 1 := by
    intro g gE x2g o qo og oT no o1 o2 o3
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ag, ha⟩ := mem_filter.1 ha
    obtain ⟨bg, hb⟩ := mem_filter.1 hb
    have ag := mem_of_mem_erase ag
    have bg := mem_of_mem_erase bg
    by_contra hne
    exact kill o a b (fork_tri hl qo (hN a (near2 g gE x2g a ag)) (hN b (near2 g gE x2g b bg))
      gE og ag bg hne ha hb) no o1 o2 o3 o (by simp) oT
  have card4 : ∀ g ∈ H.E, x2 ∈ g → (g.erase x2).card = 4 := fun g gE x2g => by
    rw [card_erase_of_mem x2g, H.uniform g gE]
  have props : ∀ g ∈ H.E, x2 ∈ g → g ≠ f1 → g ≠ f2 → ∀ c ∈ g, c ≠ x2 →
      c ≠ x1 ∧ c ≠ x3 ∧ H.deg c = 4 :=
    fun g gE x2g n1 n2 c cg c2 =>
      have h := F.not_T2 hl gE x2g n1 n2 cg c2
      ⟨h.1, h.2, hN c (near2 g gE x2g c cg)⟩
  have choose_c : ∃ c ∈ g2, H.deg c = 4 ∧ c ≠ x2 ∧ c ≠ x1 ∧ c ≠ x3 ∧
      (c ≠ d → ¬ H.Ad c d) ∧ (c ≠ d' → ¬ H.Ad c d') := by
    by_cases hdg : d ∈ g2
    · exact ⟨d, hdg, qd, d2, d1, d3, fun h => absurd rfl h, fun h a => dd h a.symm⟩
    by_cases hd'g : d' ∈ g2
    · exact ⟨d', hd'g, qd', d'2, d'1, d'3, fun h a => dd h.symm a, fun h => absurd rfl h⟩
    obtain ⟨c, hc⟩ : ((g2.erase x2) \ (((g2.erase x2).filter fun c => H.Ad d c)
        ∪ ((g2.erase x2).filter fun c => H.Ad d' c))).Nonempty := by
      refine card_pos.1 ?_
      have h1 := le_card_sdiff (((g2.erase x2).filter fun c => H.Ad d c)
        ∪ ((g2.erase x2).filter fun c => H.Ad d' c)) (g2.erase x2)
      have h2 := card_union_le ((g2.erase x2).filter fun c => H.Ad d c)
        ((g2.erase x2).filter fun c => H.Ad d' c)
      have h3 := one g2 F.g2E F.xg2 d qd hdg dT nd d1 d2 d3
      have h4 := one g2 F.g2E F.xg2 d' qd' hd'g d'T nd' d'1 d'2 d'3
      have h5 := card4 g2 F.g2E F.xg2
      omega
    obtain ⟨cS, hn⟩ := mem_sdiff.1 hc
    obtain ⟨c2, cg⟩ := mem_erase.1 cS
    obtain ⟨c1, c3, qc⟩ := props g2 F.g2E F.xg2 F.n21 F.n22 c cg c2
    refine ⟨c, cg, qc, c2, c1, c3, fun _ a => ?_, fun _ a => ?_⟩
    · exact hn (mem_union_left _ (mem_filter.2 ⟨cS, a.symm⟩))
    · exact hn (mem_union_right _ (mem_filter.2 ⟨cS, a.symm⟩))
  obtain ⟨c, cg, qc, c2, c1, c3, cd, cd'⟩ := choose_c
  have nc : H.Near x1 x2 x3 c := near2 g2 F.g2E F.xg2 c cg
  have cg2' : c ∉ g2' := fun h => F.n2 (hl.eq c2 qc t.qb F.g2E F.g2'E cg F.xg2 h F.xg2')
  have choose_c' : ∃ c' ∈ g2', H.deg c' = 4 ∧ c' ≠ x2 ∧ c' ≠ x1 ∧ c' ≠ x3 ∧
      (c' ≠ d → ¬ H.Ad c' d) ∧ (c' ≠ d' → ¬ H.Ad c' d') ∧ ¬ H.Ad c' c := by
    by_cases hdg : d ∈ g2'
    · have hcd : c ≠ d := fun h => cg2' (h ▸ hdg)
      exact ⟨d, hdg, qd, d2, d1, d3, fun h => absurd rfl h, fun h a => dd h a.symm,
        fun a => cd hcd a.symm⟩
    by_cases hd'g : d' ∈ g2'
    · have hcd : c ≠ d' := fun h => cg2' (h ▸ hd'g)
      exact ⟨d', hd'g, qd', d'2, d'1, d'3, fun h a => dd h.symm a, fun h => absurd rfl h,
        fun a => cd' hcd a.symm⟩
    have onec : ((g2'.erase x2).filter fun a => H.Ad c a).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have tri : ∀ a ∈ (g2'.erase x2).filter (fun a => H.Ad c a),
          ({c, a, x2} : Finset ℕ) = T' ∧ a ≠ c ∧ a ≠ x2 := by
        intro a ha
        obtain ⟨ag, ha⟩ := mem_filter.1 ha
        obtain ⟨a2, ag⟩ := mem_erase.1 ag
        have ac : a ≠ c := fun h => cg2' (h ▸ ag)
        have h := apex_tri hl t.qb qc (hN a (near2 g2' F.g2'E F.xg2' a ag)) F.g2E F.g2'E F.n2
          F.xg2 F.xg2' cg ag c2 a2 ac.symm ha
        refine ⟨hT.only c a x2 h (fun heq => ?_) (Or.inl nc), ac, a2⟩
        have : c ∈ ({x1, x2, x3} : Finset ℕ) := heq ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        exacts [c1 h, c2 h, c3 h]
      obtain ⟨hA, _, _⟩ := tri a ha
      obtain ⟨hB, bc, b2⟩ := tri b hb
      have : b ∈ ({c, a, x2} : Finset ℕ) := by rw [hA, ← hB]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      exacts [absurd h bc, h.symm, absurd h b2]
    obtain ⟨c', hc'⟩ : ((g2'.erase x2) \ ((((g2'.erase x2).filter fun a => H.Ad d a)
        ∪ ((g2'.erase x2).filter fun a => H.Ad d' a))
        ∪ ((g2'.erase x2).filter fun a => H.Ad c a))).Nonempty := by
      refine card_pos.1 ?_
      have h1 := le_card_sdiff ((((g2'.erase x2).filter fun a => H.Ad d a)
        ∪ ((g2'.erase x2).filter fun a => H.Ad d' a))
        ∪ ((g2'.erase x2).filter fun a => H.Ad c a)) (g2'.erase x2)
      have h2 := card_union_le ((g2'.erase x2).filter fun a => H.Ad d a)
        ((g2'.erase x2).filter fun a => H.Ad d' a)
      have h2' := card_union_le (((g2'.erase x2).filter fun a => H.Ad d a)
        ∪ ((g2'.erase x2).filter fun a => H.Ad d' a)) ((g2'.erase x2).filter fun a => H.Ad c a)
      have h3 := one g2' F.g2'E F.xg2' d qd hdg dT nd d1 d2 d3
      have h4 := one g2' F.g2'E F.xg2' d' qd' hd'g d'T nd' d'1 d'2 d'3
      have h5 := card4 g2' F.g2'E F.xg2'
      omega
    obtain ⟨cS, hn⟩ := mem_sdiff.1 hc'
    obtain ⟨c'2, c'g⟩ := mem_erase.1 cS
    obtain ⟨c'1, c'3, qc'⟩ := props g2' F.g2'E F.xg2' F.n2'1 F.n2'2 c' c'g c'2
    refine ⟨c', c'g, qc', c'2, c'1, c'3, fun _ a => ?_, fun _ a => ?_, fun a => ?_⟩
    · exact hn (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨cS, a.symm⟩)))
    · exact hn (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨cS, a.symm⟩)))
    · exact hn (mem_union_right _ (mem_filter.2 ⟨cS, a.symm⟩))
  obtain ⟨c', c'g, qc', c'2, c'1, c'3, c'd, c'd', cc⟩ := choose_c'
  have cx1 : ∀ w g, g ∈ H.E → x2 ∈ g → g ≠ f1 → w ∈ g → H.deg w = 4 → w ≠ x2 → w ≠ x1 →
      w ≠ x3 → ¬ H.Ad w x1 := fun w g gE x2g n1 wg qw w2 w1 w3 h =>
    kill w x1 x2 (apex_tri hl t.qb qw t.qa gE t.fE n1 x2g t.bf wg t.af w2 t.ab w1 h)
      (near2 g gE x2g w wg) w1 w2 w3 x1 (by simp) x1T
  have cz : ∀ w g, g ∈ H.E → x2 ∈ g → g ≠ f2 → w ∈ g → H.deg w = 4 → w ≠ x2 → w ≠ z →
      w ≠ x1 → w ≠ x3 → ¬ H.Ad w z := fun w g gE x2g n2 wg qw w2 wz w1 w3 h =>
    kill w z x2 (apex_tri hl t.qb qw qz gE t.gE n2 x2g t.bg wg zf w2 z2 wz h)
      (near2 g gE x2g w wg) w1 w2 w3 z (by simp) zT
  have hsi : H.SI {c', c, d', d, z, x1} := by
    refine si_insert (si_insert (si_insert (si_insert (si_insert
      (si_insert si_empty (a := x1) (by simp)) ?_) ?_) ?_) ?_) ?_
    · simp only [insert_empty_eq, mem_singleton]
      rintro y rfl _
      exact x1z
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl) h
      · exact zd d g3 F.g3E F.xg3 F.n32 dg qd d3 h d1 d2 nd
      · exact x1d d g3 F.g3E F.xg3 F.n33 dg qd d3 d1 d2 nd
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl | rfl) h
      · exact dd h.symm
      · exact zd d' g3' F.g3'E F.xg3' F.n3'2 d'g qd' d'3 h d'1 d'2 nd'
      · exact x1d d' g3' F.g3'E F.xg3' F.n3'3 d'g qd' d'3 d'1 d'2 nd'
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl | rfl | rfl) h
      · exact cd' h
      · exact cd h
      · exact cz c g2 F.g2E F.xg2 F.n22 cg qc c2 h c1 c3
      · exact cx1 c g2 F.g2E F.xg2 F.n21 cg qc c2 c1 c3
    · simp only [insert_empty_eq, mem_insert, mem_singleton]
      rintro y (rfl | rfl | rfl | rfl | rfl) h
      · exact cc
      · exact c'd' h
      · exact c'd h
      · exact cz c' g2' F.g2'E F.xg2' F.n2'2 c'g qc' c'2 h c'1 c'3
      · exact cx1 c' g2' F.g2'E F.xg2' F.n2'1 c'g qc' c'2 c'1 c'3
  refine F.finish zf dg d'g cg c'g qz qd qd' qc qc' hsi ?_ ?_
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨c'2.symm, c2.symm, d'2.symm, d2.symm, z2.symm, t.ab.symm⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨c'3.symm, c3.symm, d'3.symm, d3.symm, z3.symm, t.ca⟩

/-- the further edges at two corners of a triangle -/
theorem exists_frame {x1 x2 x3 : ℕ} {f1 f2 f3 : Finset ℕ} (t : H.Tri x1 x2 x3 f1 f2 f3) :
    ∃ g2 g2' g3 g3', H.Frame x1 x2 x3 f1 f2 f3 g2 g2' g3 g3' := by
  obtain ⟨g2, h2, g2', h2', x2a, x2b, n, a1, a2, b1, b2⟩ :=
    two_more t.qb t.fE t.gE t.bf t.bg t.fg
  obtain ⟨g3, h3, g3', h3', x3a, x3b, m, c1, c2, d1, d2⟩ :=
    two_more t.qc t.gE t.hE t.cg t.ch t.gh
  exact ⟨g2, g2', g3, g3', ⟨t, h2, h2', h3, h3', x2a, x2b, x3a, x3b, n, a1, a2, b1, b2,
    m, c1, c2, d1, d2⟩⟩

theorem near_rotate {x1 x2 x3 w : ℕ} : H.Near x2 x3 x1 w ↔ H.Near x1 x2 x3 w := by
  unfold Near
  constructor <;> rintro ((h | h | h) | (h | h | h)) <;> simp [*]

theorem OneOther.rotate {x1 x2 x3 : ℕ} {T' : Finset ℕ} (h : H.OneOther x1 x2 x3 T') :
    H.OneOther x2 x3 x1 T' := by
  have e : ({x2, x3, x1} : Finset ℕ) = {x1, x2, x3} := by
    ext; simp only [mem_insert, mem_singleton]; tauto
  refine ⟨h.shape, e ▸ h.ne, fun a b c t ne n => h.only a b c t (e ▸ ne) ?_⟩
  simpa only [near_rotate] using n

/-- **Theorem 17** (`L = 3`, one other triangle nearby). -/
theorem theorem17 (hl : H.NoTwo) {x1 x2 x3 : ℕ} {f1 f2 f3 : Finset ℕ}
    (t : H.Tri x1 x2 x3 f1 f2 f3) (hN : ∀ w, H.Near x1 x2 x3 w → H.deg w = 4)
    {T' : Finset ℕ} (hT : H.OneOther x1 x2 x3 T') :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, H.deg y = 4) ∧ H.SI Y ∧
      (∃ a b, a ≠ b ∧ a ∈ ({x1, x2, x3} : Finset ℕ) ∧ b ∈ ({x1, x2, x3} : Finset ℕ) ∧
        ∀ e ∈ H.E, a ∈ e ∨ b ∈ e → ¬ Disjoint e Y) ∧ Y.card ≤ 6 ∧ 0 ≤ H.margin9 Y := by
  have out : x1 ∉ T' ∨ x2 ∉ T' ∨ x3 ∉ T' := by
    by_contra h
    simp only [not_or, not_not] at h
    have hs : ({x1, x2, x3} : Finset ℕ) ⊆ T' := by
      simp only [insert_subset_iff, singleton_subset_iff]; exact h
    have h3 : ({x1, x2, x3} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem, card_pair t.bc]
      simp [t.ab, t.ca.symm]
    have : T'.card ≤ 3 := by
      rcases hT.shape with h0 | ⟨p, q, r, _, h'⟩
      · simp [h0]
      · rw [h']; exact card_le_three
    exact hT.ne (eq_of_subset_of_card_le hs (by omega)).symm
  have go : ∀ {y1 y2 y3 : ℕ} {k1 k2 k3 : Finset ℕ}, H.Tri y1 y2 y3 k1 k2 k3 →
      (∀ w, H.Near y1 y2 y3 w → H.deg w = 4) → H.OneOther y1 y2 y3 T' → y1 ∉ T' →
      ∃ Y : Finset ℕ, (∀ y ∈ Y, H.deg y = 4) ∧ H.SI Y ∧
        (∀ e ∈ H.E, y2 ∈ e ∨ y3 ∈ e → ¬ Disjoint e Y) ∧ Y.card ≤ 6 ∧ 0 ≤ H.margin9 Y := by
    intro y1 y2 y3 k1 k2 k3 t hN hT h
    obtain ⟨g2, g2', g3, g3', F⟩ := exists_frame t
    exact theorem17_labelled hl F hN hT h
  rcases out with h | h | h
  · obtain ⟨Y, a, b, c, d, e⟩ := go t hN hT h
    exact ⟨Y, a, b, ⟨x2, x3, t.bc, by simp, by simp, c⟩, d, e⟩
  · obtain ⟨Y, a, b, c, d, e⟩ :=
      go t.rotate (fun w hw => hN w (near_rotate.1 hw)) hT.rotate h
    exact ⟨Y, a, b, ⟨x3, x1, t.ca, by simp, by simp, c⟩, d, e⟩
  · obtain ⟨Y, a, b, c, d, e⟩ := go t.rotate.rotate
      (fun w hw => hN w (near_rotate.1 (near_rotate.1 hw))) hT.rotate.rotate h
    exact ⟨Y, a, b, ⟨x1, x2, t.ab, by simp, by simp, c⟩, d, e⟩

/-! ## Theorem 18 (`L = 2`) -/

/-- `w` lies on a `Q`-cycle of length 2 or 3 -/
def Short (H : Hypergraph) (w : ℕ) : Prop := (∃ b, H.Two w b) ∨ H.OnTri w

/-- **Theorem 18** (`L = 2`, avoiding short-cycle vertices). `h, h'` are two edges at both `u`
and `v`; `c` chooses a vertex in each edge at `v` not containing `u`. -/
theorem theorem18 {u v : ℕ} {h h' : Finset ℕ} (uv : u ≠ v) (qu : H.deg u = 4) (qv : H.deg v = 4)
    (hE : h ∈ H.E) (h'E : h' ∈ H.E) (hh : h ≠ h') (uh : u ∈ h) (vh : v ∈ h) (uh' : u ∈ h')
    (vh' : v ∈ h') (c : Finset ℕ → ℕ)
    (hc : ∀ g ∈ H.E, v ∈ g → u ∉ g →
      c g ∈ g ∧ H.deg (c g) = 4 ∧ c g ≠ v ∧ ¬ H.Short (c g)) :
    let Y := insert u ((H.E.filter fun g => v ∈ g ∧ u ∉ g).image c)
    (∀ y ∈ Y, H.deg y = 4) ∧ H.SI Y ∧ (∀ e ∈ H.E, v ∈ e → ¬ Disjoint e Y) ∧ Y.card ≤ 3 ∧
      0 ≤ H.margin9 Y := by
  intro Y
  set G := H.E.filter fun g => v ∈ g ∧ u ∉ g with hG
  have mem : ∀ y ∈ G.image c, ∃ g ∈ H.E, v ∈ g ∧ u ∉ g ∧ y = c g := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hy
    obtain ⟨a, b, d⟩ := mem_filter.1 hg
    exact ⟨g, a, b, d, rfl⟩
  have hQ : ∀ y ∈ Y, H.deg y = 4 := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact qu
    · obtain ⟨g, a, b, d, rfl⟩ := mem y hy
      exact (hc g a b d).2.1
  -- the chosen vertices
  have two : ∀ w g k, H.deg w = 4 → w ≠ v → g ∈ H.E → k ∈ H.E → g ≠ k → w ∈ g → v ∈ g →
      w ∈ k → v ∈ k → H.Short w := fun w g k qw wv gE kE gk a b d e =>
    Or.inl ⟨v, wv, qw, qv, g, gE, k, kE, gk, a, b, d, e⟩
  have cc : ∀ a ∈ G.image c, ∀ b ∈ G.image c, a ≠ b → ¬ H.Ad a b := by
    rintro a ha b hb ab ⟨k, kE, ak, bk⟩
    obtain ⟨g, gE, vg, ug, rfl⟩ := mem a ha
    obtain ⟨g', g'E, vg', ug', rfl⟩ := mem b hb
    obtain ⟨ag, qa, av, na⟩ := hc g gE vg ug
    obtain ⟨bg, qb, bv, nb⟩ := hc g' g'E vg' ug'
    have gg : g ≠ g' := fun e => ab (by rw [e])
    by_cases h1 : k = g
    · exact nb (two _ g g' qb bv gE g'E gg (h1 ▸ bk) vg bg vg')
    by_cases h2 : k = g'
    · exact na (two _ g g' qa av gE g'E gg ag vg (h2 ▸ ak) vg')
    exact na (Or.inr ⟨c g', v, k, g', g, ab, bv, av.symm, qa, qb, qv, kE, g'E, gE, h2,
      gg.symm, Ne.symm h1, ak, bk, bg, vg', vg, ag⟩)
  have uc : ∀ a ∈ G.image c, u ≠ a → ¬ H.Ad u a := by
    rintro a ha ua ⟨k, kE, uk, ak⟩
    obtain ⟨g, gE, vg, ug, rfl⟩ := mem a ha
    obtain ⟨ag, qa, av, na⟩ := hc g gE vg ug
    have kg : k ≠ g := fun e => ug (e ▸ uk)
    by_cases vk : v ∈ k
    · exact na (two _ k g qa av kE gE kg ak vk ag vg)
    have hk : h ≠ k := fun e => vk (e ▸ vh)
    have gh : g ≠ h := fun e => ug (e ▸ uh)
    exact na (Or.inr ⟨u, v, k, h, g, ua.symm, uv, av.symm, qa, qu, qv, kE, hE, gE, hk.symm,
      gh.symm, kg.symm, ak, uk, uh, vh, vg, ag⟩)
  have hsi : H.SI Y := by
    have base : H.SI (G.image c) := by
      intro e he
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ae, aY⟩ := mem_inter.1 ha
      obtain ⟨be, bY⟩ := mem_inter.1 hb
      by_contra hne
      exact cc a aY b bY hne ⟨e, he, ae, be⟩
    exact si_insert base uc
  have hm : ∀ e ∈ H.E, v ∈ e → ¬ Disjoint e Y := by
    intro e he ve hd
    by_cases ue : u ∈ e
    · exact disjoint_left.1 hd ue (mem_insert_self _ _)
    · exact disjoint_left.1 hd (hc e he ve ue).1
        (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨he, ve, ue⟩)))
  have hcard : Y.card ≤ 3 := by
    have h1 : G ⊆ ((H.E.filter fun e => v ∈ e).erase h).erase h' := by
      intro g hg
      obtain ⟨a, b, d⟩ := mem_filter.1 hg
      exact mem_erase.2 ⟨fun e => d (e ▸ uh'), mem_erase.2 ⟨fun e => d (e ▸ uh),
        mem_filter.2 ⟨a, b⟩⟩⟩
    have h2 := card_le_card h1
    rw [card_erase_of_mem (mem_erase.2 ⟨hh.symm, mem_filter.2 ⟨h'E, vh'⟩⟩),
      card_erase_of_mem (mem_filter.2 ⟨hE, vh⟩), show (H.E.filter fun e => v ∈ e).card = 4 from qv]
      at h2
    have h3 := card_insert_le u (G.image c)
    have h4 := card_image_le (s := G) (f := c)
    show (insert u (G.image c)).card ≤ 3
    omega
  refine ⟨hQ, hsi, hm, hcard, ?_⟩
  have vY : v ∉ Y := by
    intro hv
    rcases mem_insert.1 hv with e | hv
    · exact uv e.symm
    · obtain ⟨g, a, b, d, e⟩ := mem v hv
      exact (hc g a b d).2.2.1 e.symm
  have := isolation (H := H) (Y := Y) (I := {v}) hQ hsi (by simp [qv]) (by simpa using vY)
    (by simpa using hm)
  rw [card_singleton] at this
  omega

/-! ## Theorems 20 and 21 (crowded edge) -/

/-- `y ∈ Q` is an apex of `(u, v)` over the edge `h` -/
structure Apex (H : Hypergraph) (u v : ℕ) (h : Finset ℕ) (y : ℕ) : Prop where
  q : H.deg y = 4
  nu : y ≠ u
  nv : y ≠ v
  eu : ∃ e ∈ H.E, e ≠ h ∧ u ∈ e ∧ y ∈ e
  ev : ∃ e ∈ H.E, e ≠ h ∧ v ∈ e ∧ y ∈ e

/-- the common data of the crowded edge -/
structure Crowded (H : Hypergraph) (u v : ℕ) (h : Finset ℕ) : Prop where
  uv : u ≠ v
  qu : H.deg u = 4
  qv : H.deg v = 4
  hE : h ∈ H.E
  uh : u ∈ h
  vh : v ∈ h

theorem Crowded.swap {u v : ℕ} {h : Finset ℕ} (C : H.Crowded u v h) : H.Crowded v u h :=
  ⟨C.uv.symm, C.qv, C.qu, C.hE, C.vh, C.uh⟩

theorem Apex.swap {u v y : ℕ} {h : Finset ℕ} (a : H.Apex u v h y) : H.Apex v u h y :=
  ⟨a.q, a.nv, a.nu, a.ev, a.eu⟩

theorem Apex.not_mem {u v y : ℕ} {h : Finset ℕ} (a : H.Apex u v h y) (C : H.Crowded u v h)
    (hl : H.NoTwo) : y ∉ h := by
  intro yh
  obtain ⟨e, he, eh, ue, ye⟩ := a.eu
  exact eh (hl.eq a.nu a.q C.qu he C.hE ye ue yh C.uh)

/-- the edges at `u` other than `h` which miss `S` are at most `3 − |S|` -/
theorem card_uncovered {u v : ℕ} {h : Finset ℕ} (C : H.Crowded u v h) {S : Finset ℕ}
    (hS : ∀ y ∈ S, H.Apex u v h y) (hsi : H.SI S) :
    ((H.E.filter fun e => u ∈ e ∧ e ≠ h ∧ Disjoint e S)).card + S.card ≤ 3 := by
  have key : ∀ y ∈ S, ∃ e ∈ H.E, e ≠ h ∧ u ∈ e ∧ y ∈ e := fun y hy => (hS y hy).eu
  choose! e he using key
  set U := H.E.filter fun e => u ∈ e ∧ e ≠ h ∧ Disjoint e S with hU
  have inj : Set.InjOn e S := by
    intro a ha b hb hab
    refine card_le_one.1 (hsi (e a) (he a ha).1) a (mem_inter.2 ⟨(he a ha).2.2.2, ha⟩) b
      (mem_inter.2 ⟨?_, hb⟩)
    rw [hab]
    exact (he b hb).2.2.2
  have dis : Disjoint U (S.image e) := by
    refine disjoint_left.2 fun f hf hf' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hf'
    exact disjoint_left.1 (mem_filter.1 hf).2.2.2 (he y hy).2.2.2 hy
  have sub : U ∪ S.image e ⊆ (H.E.filter fun e => u ∈ e).erase h := by
    intro f hf
    rcases mem_union.1 hf with hf | hf
    · obtain ⟨a, b, c, _⟩ := mem_filter.1 hf
      exact mem_erase.2 ⟨c, mem_filter.2 ⟨a, b⟩⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
      exact mem_erase.2 ⟨(he y hy).2.1, mem_filter.2 ⟨(he y hy).1, (he y hy).2.2.1⟩⟩
  have h1 := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injOn inj,
    card_erase_of_mem (mem_filter.2 ⟨C.hE, C.uh⟩),
    show (H.E.filter fun e => u ∈ e).card = 4 from C.qu] at h1
  exact h1

/-- **Theorem 20**, general count: apexes `S`, a vertex `z` of `h`, and a vertex `k e` in each
edge at `u` or `v` other than `h` which misses `S`. -/
theorem theorem20_general {u v z : ℕ} {h : Finset ℕ} (C : H.Crowded u v h) (hl : H.NoTwo)
    {S : Finset ℕ} (hS : ∀ y ∈ S, H.Apex u v h y) (zh : z ∈ h) (zu : z ≠ u) (zv : z ≠ v)
    (qz : H.deg z = 4) (k : Finset ℕ → ℕ)
    (hk : ∀ e ∈ H.E, (u ∈ e ∨ v ∈ e) → e ≠ h → Disjoint e S →
      k e ∈ e ∧ H.deg (k e) = 4 ∧ k e ≠ u ∧ k e ≠ v)
    {Y : Finset ℕ}
    (hY : Y = insert z (S ∪ ((H.E.filter fun e => u ∈ e ∧ e ≠ h ∧ Disjoint e S).image k
      ∪ (H.E.filter fun e => v ∈ e ∧ e ≠ h ∧ Disjoint e S).image k)))
    (hsiY : H.SI Y) :
    (∀ e ∈ H.E, u ∈ e ∨ v ∈ e → ¬ Disjoint e Y) ∧ Y.card ≤ 7 - S.card ∧
      9 * (S.card : ℤ) - 9 ≤ H.margin9 Y := by
  set U := H.E.filter fun e => u ∈ e ∧ e ≠ h ∧ Disjoint e S with hU
  set W := H.E.filter fun e => v ∈ e ∧ e ≠ h ∧ Disjoint e S with hW
  have hsiS : H.SI S := fun e he =>
    (card_le_card (inter_subset_inter_left (by
      rw [hY]; exact subset_union_left.trans (subset_insert _ _)))).trans (hsiY e he)
  have cu := card_uncovered C hS hsiS
  have cv := card_uncovered C.swap (fun y hy => (hS y hy).swap) hsiS
  rw [← hU] at cu
  rw [← hW] at cv
  have memK : ∀ y ∈ U.image k ∪ W.image k, H.deg y = 4 ∧ y ≠ u ∧ y ≠ v := by
    intro y hy
    rcases mem_union.1 hy with hy | hy <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hy <;>
      obtain ⟨a, b, c, d⟩ := mem_filter.1 he
    · exact (hk e a (Or.inl b) c d).2
    · exact (hk e a (Or.inr b) c d).2
  have hQ : ∀ y ∈ Y, H.deg y = 4 := by
    intro y hy
    rw [hY] at hy
    rcases mem_insert.1 hy with rfl | hy
    · exact qz
    rcases mem_union.1 hy with hy | hy
    · exact (hS y hy).q
    · exact (memK y hy).1
  have nY : ∀ w, (∀ y ∈ S, y ≠ w) → z ≠ w → (w = u ∨ w = v) → w ∉ Y := by
    intro w a b c hw
    rw [hY] at hw
    rcases mem_insert.1 hw with e | hw
    · exact b e.symm
    rcases mem_union.1 hw with hw | hw
    · exact a w hw rfl
    · rcases c with rfl | rfl
      exacts [(memK _ hw).2.1 rfl, (memK _ hw).2.2 rfl]
  have uY : u ∉ Y := nY u (fun y hy => (hS y hy).nu) zu (Or.inl rfl)
  have vY : v ∉ Y := nY v (fun y hy => (hS y hy).nv) zv (Or.inr rfl)
  have zY : z ∈ Y := hY ▸ mem_insert_self _ _
  have hm : ∀ e ∈ H.E, u ∈ e ∨ v ∈ e → ¬ Disjoint e Y := by
    intro e he huv hd
    by_cases eh : e = h
    · exact disjoint_left.1 hd (eh ▸ zh) zY
    by_cases hdS : Disjoint e S
    · have h1 := (hk e he huv eh hdS).1
      refine disjoint_left.1 hd h1 ?_
      rw [hY]
      refine mem_insert_of_mem (mem_union_right _ ?_)
      rcases huv with a | a
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨he, a, eh, hdS⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨he, a, eh, hdS⟩))
    · obtain ⟨y, ye, yS⟩ := not_disjoint_iff.1 hdS
      exact disjoint_left.1 hd ye (hY ▸ mem_insert_of_mem (mem_union_left _ yS))
  have hcard : Y.card + S.card ≤ 7 := by
    have h1 := card_insert_le z (S ∪ (U.image k ∪ W.image k))
    have h2 := card_union_le S (U.image k ∪ W.image k)
    have h3 := card_union_le (U.image k) (W.image k)
    have h4 := card_image_le (s := U) (f := k)
    have h5 := card_image_le (s := W) (f := k)
    rw [← hY] at h1
    omega
  refine ⟨hm, by omega, ?_⟩
  have := isolation (H := H) (Y := Y) (I := {u, v}) hQ hsiY
    (by simp [C.qu, C.qv])
    (by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨uY, vY⟩)
    (by
      simp only [mem_insert, mem_singleton]
      rintro w (rfl | rfl) e he hw
      · exact hm e he (Or.inl hw)
      · exact hm e he (Or.inr hw))
  rw [card_pair C.uv] at this
  omega

/-- **Theorem 20** (crowded edge, three apexes). -/
theorem theorem20 {u v z y1 y2 y3 : ℕ} {h : Finset ℕ} (C : H.Crowded u v h) (hl : H.NoTwo)
    (a1 : H.Apex u v h y1) (a2 : H.Apex u v h y2) (a3 : H.Apex u v h y3)
    (n12 : y1 ≠ y2) (n13 : y1 ≠ y3) (n23 : y2 ≠ y3) (hsi : H.SI {y1, y2, y3})
    (zh : z ∈ h) (zu : z ≠ u) (zv : z ≠ v) (qz : H.deg z = 4)
    (hz : ∀ y ∈ ({y1, y2, y3} : Finset ℕ), ¬ H.Ad z y) :
    H.SI {z, y1, y2, y3} ∧ (∀ e ∈ H.E, u ∈ e ∨ v ∈ e → ¬ Disjoint e {z, y1, y2, y3}) ∧
      18 ≤ H.margin9 {z, y1, y2, y3} := by
  set S : Finset ℕ := {y1, y2, y3} with hSdef
  have hS : ∀ y ∈ S, H.Apex u v h y := by
    simp only [hSdef, mem_insert, mem_singleton]
    rintro y (rfl | rfl | rfl)
    exacts [a1, a2, a3]
  have h3 : S.card = 3 := by
    rw [hSdef, card_insert_of_notMem, card_pair n23]
    simp [n12, n13]
  have hsiY : H.SI (insert z S) := si_insert hsi fun y hy _ => hz y hy
  have empty : ∀ w x, H.Crowded w x h → (∀ y ∈ S, H.Apex w x h y) →
      H.E.filter (fun e => w ∈ e ∧ e ≠ h ∧ Disjoint e S) = ∅ := by
    intro w x C' hS'
    have := card_uncovered C' hS' hsi
    exact card_eq_zero.1 (by omega)
  have eu := empty u v C hS
  have ev := empty v u C.swap fun y hy => (hS y hy).swap
  have hyp := theorem20_general C hl hS zh zu zv qz (fun _ => 0) (by
    intro e he huv eh hd
    exfalso
    rcases huv with a | a
    · have : e ∈ H.E.filter (fun e => u ∈ e ∧ e ≠ h ∧ Disjoint e S) :=
        mem_filter.2 ⟨he, a, eh, hd⟩
      rw [eu] at this
      exact notMem_empty _ this
    · have : e ∈ H.E.filter (fun e => v ∈ e ∧ e ≠ h ∧ Disjoint e S) :=
        mem_filter.2 ⟨he, a, eh, hd⟩
      rw [ev] at this
      exact notMem_empty _ this)
    (Y := insert z S) (by rw [eu, ev]; simp) hsiY
  refine ⟨hsiY, hyp.1, ?_⟩
  have := hyp.2.2
  rw [h3] at this
  simpa using this

/-- **Theorem 21** (crowded edge, blocked, one fully blocked `z`). -/
theorem theorem21 {u v zj zk y1 y2 y3 : ℕ} {h : Finset ℕ} (C : H.Crowded u v h) (hl : H.NoTwo)
    (a1 : H.Apex u v h y1) (a2 : H.Apex u v h y2) (a3 : H.Apex u v h y3)
    (n12 : y1 ≠ y2) (n13 : y1 ≠ y3) (n23 : y2 ≠ y3) (hsi : H.SI {y1, y2, y3})
    (jh : zj ∈ h) (ju : zj ≠ u) (jv : zj ≠ v) (qj : H.deg zj = 4)
    (kh : zk ∈ h) (ku : zk ≠ u) (kv : zk ≠ v) (qk : H.deg zk = 4) (jk : zj ≠ zk)
    (hj : ∀ y ∈ ({y1, y2, y3} : Finset ℕ), H.Ad zj y)
    (hk : (({y1, y2, y3} : Finset ℕ).filter fun y => H.Ad zk y).card = 1) :
    (∀ e ∈ H.E, u ∈ e ∨ v ∈ e ∨ zj ∈ e → ¬ Disjoint e {zk, y1, y2, y3}) ∧
      H.rho {zk, y1, y2, y3} = 1 ∧ 18 ≤ H.margin9 {zk, y1, y2, y3} := by
  set S : Finset ℕ := {y1, y2, y3} with hSdef
  set Y : Finset ℕ := insert zk S with hYdef
  have hS : ∀ y ∈ S, H.Apex u v h y := by
    simp only [hSdef, mem_insert, mem_singleton]
    rintro y (rfl | rfl | rfl)
    exacts [a1, a2, a3]
  have h3 : S.card = 3 := by
    rw [hSdef, card_insert_of_notMem, card_pair n23]
    simp [n12, n13]
  have yh : ∀ y ∈ S, y ∉ h := fun y hy => (hS y hy).not_mem C hl
  have kS : zk ∉ S := fun hz => yh _ hz kh
  have jS : zj ∉ S := fun hz => yh _ hz jh
  have hY4 : Y.card = 4 := by rw [hYdef, card_insert_of_notMem kS, h3]
  have hQ : ∀ y ∈ Y, H.deg y = 4 := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact qk
    · exact (hS y hy).q
  have nu : u ∉ Y := by
    intro hu
    rcases mem_insert.1 hu with e | hu
    · exact ku e.symm
    · exact (hS u hu).nu rfl
  have nv : v ∉ Y := by
    intro hv
    rcases mem_insert.1 hv with e | hv
    · exact kv e.symm
    · exact (hS v hv).nv rfl
  have nj : zj ∉ Y := by
    intro hz
    rcases mem_insert.1 hz with e | hz
    · exact jk e
    · exact jS hz
  have zkY : zk ∈ Y := mem_insert_self _ _
  have mY : ∀ y ∈ S, y ∈ Y := fun y hy => mem_insert_of_mem hy
  -- edges at `u` and `v`
  have atw : ∀ w x, H.Crowded w x h → (∀ y ∈ S, H.Apex w x h y) →
      ∀ e ∈ H.E, w ∈ e → e ≠ h → ¬ Disjoint e S := by
    intro w x C' hS' e he we eh hd
    have := card_uncovered C' hS' hsi
    have h0 : H.E.filter (fun e => w ∈ e ∧ e ≠ h ∧ Disjoint e S) = ∅ :=
      card_eq_zero.1 (by omega)
    have : e ∈ H.E.filter (fun e => w ∈ e ∧ e ≠ h ∧ Disjoint e S) :=
      mem_filter.2 ⟨he, we, eh, hd⟩
    rw [h0] at this
    exact notMem_empty _ this
  -- edges at `zj`
  have jkey : ∀ y ∈ S, ∃ e ∈ H.E, zj ∈ e ∧ y ∈ e := hj
  choose! g hg using jkey
  have gh : ∀ y ∈ S, g y ≠ h := fun y hy e => yh y hy (e ▸ (hg y hy).2.2)
  have ginj : Set.InjOn g S := by
    intro a ha b hb hab
    refine card_le_one.1 (hsi (g a) (hg a ha).1) a (mem_inter.2 ⟨(hg a ha).2.2, ha⟩) b
      (mem_inter.2 ⟨?_, hb⟩)
    rw [hab]
    exact (hg b hb).2.2
  have atj : ∀ e ∈ H.E, zj ∈ e → e ≠ h → ¬ Disjoint e S := by
    intro e he je eh hd
    have sub : S.image g ⊆ ((H.E.filter fun e => zj ∈ e).erase h).erase e := by
      intro f hf
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
      exact mem_erase.2 ⟨fun c => disjoint_left.1 hd (c ▸ (hg y hy).2.2) hy,
        mem_erase.2 ⟨gh y hy, mem_filter.2 ⟨(hg y hy).1, (hg y hy).2.1⟩⟩⟩
    have h1 := card_le_card sub
    rw [card_image_of_injOn ginj, card_erase_of_mem (mem_erase.2 ⟨eh, mem_filter.2 ⟨he, je⟩⟩),
      card_erase_of_mem (mem_filter.2 ⟨C.hE, jh⟩),
      show (H.E.filter fun e => zj ∈ e).card = 4 from qj, h3] at h1
    omega
  have hm : ∀ e ∈ H.E, u ∈ e ∨ v ∈ e ∨ zj ∈ e → ¬ Disjoint e Y := by
    intro e he hw hd
    by_cases eh : e = h
    · exact disjoint_left.1 hd (eh ▸ kh) zkY
    have : ¬ Disjoint e S := by
      rcases hw with a | a | a
      · exact atw u v C hS e he a eh
      · exact atw v u C.swap (fun y hy => (hS y hy).swap) e he a eh
      · exact atj e he a eh
    obtain ⟨y, ye, yS⟩ := not_disjoint_iff.1 this
    exact disjoint_left.1 hd ye (mY y yS)
  -- `ρ(Y) = 1`
  have hrho : H.rho Y = 1 := by
    obtain ⟨y0, hy0⟩ := card_eq_one.1 hk
    have hy0m : y0 ∈ S.filter (fun y => H.Ad zk y) := hy0 ▸ mem_singleton_self _
    obtain ⟨y0S, k0, k0E, zk0, y0k⟩ := mem_filter.1 hy0m
    have k0h : k0 ≠ h := fun e => yh y0 y0S (e ▸ y0k)
    have two : ∀ e ∈ H.E, (e ∩ Y).card - 1 = if e = k0 then 1 else 0 := by
      intro e he
      by_cases ze : zk ∈ e
      · rw [hYdef, inter_insert_of_mem ze,
          card_insert_of_notMem (fun c => kS (mem_inter.1 c).2), Nat.add_sub_cancel]
        by_cases ek : e = k0
        · rw [if_pos ek, ek]
          refine le_antisymm (hsi k0 k0E) (card_pos.2 ⟨y0, mem_inter.2 ⟨y0k, y0S⟩⟩)
        · rw [if_neg ek, card_eq_zero]
          refine eq_empty_of_forall_notMem fun y hy => ?_
          obtain ⟨ye, yS⟩ := mem_inter.1 hy
          have : y ∈ S.filter (fun y => H.Ad zk y) := mem_filter.2 ⟨yS, e, he, ze, ye⟩
          rw [hy0, mem_singleton] at this
          have yk : y ∈ k0 := this ▸ y0k
          exact ek (hl.eq (fun c => kS (by rw [c]; exact yS)) qk (hS y yS).q he k0E ze ye
            zk0 yk)
      · rw [hYdef, inter_insert_of_notMem ze, if_neg (fun c => ze (by rw [c]; exact zk0))]
        have := hsi e he
        omega
    have : H.rho Y = ∑ e ∈ H.E, ((e ∩ Y).card - 1) := by
      refine sum_subset (filter_subset _ _) fun e he hn => ?_
      have : Disjoint e Y := by
        by_contra c
        exact hn (mem_filter.2 ⟨he, c⟩)
      rw [disjoint_iff_inter_eq_empty.1 this]
      rfl
    rw [this, sum_congr rfl two, sum_ite_eq' H.E k0 (fun _ => 1), if_pos k0E]
  refine ⟨hm, hrho, ?_⟩
  have h := weighted_isolation (H := H) (Y := Y) (I := {u, v, zj})
    (fun y hy => mem_V_of_deg (by rw [hQ y hy]; decide))
    (by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_V_of_deg (by rw [C.qu]; decide), mem_V_of_deg (by rw [C.qv]; decide),
        mem_V_of_deg (by rw [qj]; decide)⟩)
    (by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨nu, nv, nj⟩)
    (by
      simp only [mem_insert, mem_singleton]
      rintro w (rfl | rfl | rfl) e he hw
      · exact hm e he (Or.inl hw)
      · exact hm e he (Or.inr (Or.inl hw))
      · exact hm e he (Or.inr (Or.inr hw)))
  have hI : ∑ x ∈ ({u, v, zj} : Finset ℕ), (a9 (H.deg x) : ℤ) = 81 := by
    rw [sum_insert (by simp [C.uv, ju.symm]), sum_pair jv.symm, C.qu, C.qv, qj]
    rfl
  have hD : ∑ y ∈ Y, (144 - (a9 (H.deg y) : ℤ) - 27 * H.deg y) = 36 := by
    rw [sum_congr rfl (g := fun _ => (9 : ℤ)) (fun y hy => by rw [hQ y hy]; rfl), sum_const, hY4]
    rfl
  rw [hI, hD, hrho] at h
  simpa using h

/-! ## Lemma 22 -/

/-- **Lemma 22** (two killers at the same vertex never block each other). The vertex `x` has
degree 4; without this the statement is false. -/
theorem lemma22 (hΔ : ∀ w, H.deg w ≤ 4) (hl : H.NoTwo) {x : ℕ} (qx : H.deg x = 4)
    {e e' : Finset ℕ} (he : e ∈ H.E) (he' : e' ∈ H.E) (ne : e ≠ e') (xe : x ∈ e) (xe' : x ∈ e')
    (hQ : ∀ w ∈ e', w ≠ x → H.deg w = 4) :
    e ∩ e' = {x} ∧
      (∀ a ∈ e, a ≠ x →
        (∀ f ∈ H.E, a ∈ f → (f ∩ e'.erase x).card ≤ 1) ∧
        ((H.E.filter fun f => a ∈ f ∧ (f ∩ e'.erase x).Nonempty)).card ≤ 3 ∧
        ((e'.erase x).filter fun b => H.Ad a b).card ≤ 3) ∧
      ∀ A ⊆ e.erase x, A.Nonempty → ∃ a ∈ A, ∃ b ∈ e'.erase x, ¬ H.Ad a b := by
  have hint : e ∩ e' = {x} := by
    ext w
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨we, we'⟩
      by_contra wx
      exact ne (hl.eq wx (hQ w we' wx) qx he he' we xe we' xe')
    · rintro rfl
      exact ⟨xe, xe'⟩
  have main : ∀ a ∈ e, a ≠ x →
      (∀ f ∈ H.E, a ∈ f → (f ∩ e'.erase x).card ≤ 1) ∧
      ((H.E.filter fun f => a ∈ f ∧ (f ∩ e'.erase x).Nonempty)).card ≤ 3 ∧
      ((e'.erase x).filter fun b => H.Ad a b).card ≤ 3 := by
    intro a ae ax
    have ae' : a ∉ e' := fun h =>
      ax (mem_singleton.1 (hint ▸ mem_inter.2 ⟨ae, h⟩))
    have one : ∀ f ∈ H.E, a ∈ f → (f ∩ e'.erase x).card ≤ 1 := by
      intro f hf af
      refine card_le_one.2 fun b hb c hc => ?_
      obtain ⟨bf, hb⟩ := mem_inter.1 hb
      obtain ⟨cf, hc⟩ := mem_inter.1 hc
      obtain ⟨bx, be'⟩ := mem_erase.1 hb
      obtain ⟨cx, ce'⟩ := mem_erase.1 hc
      by_contra bc
      exact ae' (hl.eq bc (hQ b be' bx) (hQ c ce' cx) hf he' bf cf be' ce' ▸ af)
    have three : ((H.E.filter fun f => a ∈ f ∧ (f ∩ e'.erase x).Nonempty)).card ≤ 3 := by
      have sub : (H.E.filter fun f => a ∈ f ∧ (f ∩ e'.erase x).Nonempty)
          ⊆ (H.E.filter fun f => a ∈ f).erase e := by
        intro f hf
        obtain ⟨hfE, af, b, hb⟩ := mem_filter.1 hf
        refine mem_erase.2 ⟨fun c => ?_, mem_filter.2 ⟨hfE, af⟩⟩
        obtain ⟨bf, hb⟩ := mem_inter.1 hb
        obtain ⟨bx, be'⟩ := mem_erase.1 hb
        exact bx (mem_singleton.1 (hint ▸ mem_inter.2 ⟨c ▸ bf, be'⟩))
      have h1 := card_le_card sub
      rw [card_erase_of_mem (mem_filter.2 ⟨he, ae⟩)] at h1
      have h2 : (H.E.filter fun f => a ∈ f).card ≤ 4 := hΔ a
      omega
    refine ⟨one, three, ?_⟩
    have key : ∀ b ∈ (e'.erase x).filter (fun b => H.Ad a b), ∃ f ∈ H.E, a ∈ f ∧ b ∈ f :=
      fun b hb => (mem_filter.1 hb).2
    choose! g hg using key
    refine le_trans (card_le_card_of_injOn g (fun b hb => ?_) (fun b hb c hc bc => ?_)) three
    · exact mem_filter.2 ⟨(hg b hb).1, (hg b hb).2.1,
        ⟨b, mem_inter.2 ⟨(hg b hb).2.2, (mem_filter.1 hb).1⟩⟩⟩
    · refine card_le_one.1 (one (g b) (hg b hb).1 (hg b hb).2.1) b
        (mem_inter.2 ⟨(hg b hb).2.2, (mem_filter.1 hb).1⟩) c
        (mem_inter.2 ⟨?_, (mem_filter.1 hc).1⟩)
      rw [bc]
      exact (hg c hc).2.2
  refine ⟨hint, main, fun A hA ⟨a, ha⟩ => ⟨a, ha, ?_⟩⟩
  obtain ⟨ax, ae⟩ := mem_erase.1 (hA ha)
  have h3 := (main a ae ax).2.2
  have h4 : (e'.erase x).card = 4 := by rw [card_erase_of_mem xe', H.uniform e' he']
  by_contra h
  rw [filter_true_of_mem (fun b hb => ?_)] at h3
  · omega
  · by_contra c
    exact h ⟨b, hb, c⟩

end Hypergraph

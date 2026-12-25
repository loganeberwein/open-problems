import CliqueFactors.Cert.KernelLrat
import CliqueFactors.Two.Reduction

/-!
# From CNF clauses to rooted configurations

Positions `0 … 3k` stand for the vertices: the big class is `0 … k`, the second class `k+1 … 2k`,
the third `2k+1 … 3k`. Variable `16 x + y + 1` (`x < y`) is the pair `{x, y}`; variable `17 v + 1`
says that `v ∈ Z`. A `Cex` is a counterexample to the rooted statement, laid out on positions.

Every clause of a certificate has a `Tag` naming its reason. `okF` compares tags with the bit masks
of the clauses; `holds_of_ok` shows that a counterexample satisfies every clause that passes. The
certificates are unsatisfiable *cores*: the CNF is a subset of the full encoding, which is the
direction needed here.
-/

namespace CliqueFactors.Cert

open Finset KLrat
open scoped Classical

/-! ### Computable part -/

/-- the class of a position -/
def cl (k i : ℕ) : ℕ := bif Nat.ble i k then 0 else bif Nat.ble i (2 * k) then 1 else 2
/-- the degree bound of a position -/
def bp (p2 p3 p4 i : ℕ) : ℕ := bif Nat.beq i p2 then 5 else bif or (Nat.beq i p3) (Nat.beq i p4) then 4 else 3
/-- the variable of a pair -/
def ei (x y : ℕ) : ℕ := bif Nat.blt x y then 16 * x + y + 1 else 16 * y + x + 1
/-- the variable of `v ∈ Z` -/
def zi (v : ℕ) : ℕ := 17 * v + 1
def tb (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1
def mask : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (Nat.pow 2 x) (mask l)

/-- why a clause holds in a counterexample -/
inductive Tag where
  /-- `v ∈ Z`, or `v` misses one of the `bound v` vertices of `T` -/
  | d (v : ℕ) (T : List ℕ)
  /-- `v` misses one of the `bound v + 1` vertices of `T` -/
  | D (v : ℕ) (T : List ℕ)
  /-- `Z` meets the second class -/
  | Z
  /-- `v ∉ Z`, or one of the three parts, which partition the other vertices, contains an edge -/
  | p (v : ℕ) (P0 P1 P2 : List ℕ)

inductive TF where
  | one (t : Tag)
  | app (a b : TF)

def asc : List ℕ → Bool
  | [] => true
  | x :: l => and (l.all fun y => Nat.blt x y) (asc l)
/-- all pairs of a part are in one class or listed in the clause -/
def prs (k p : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => and (l.all fun y => or (Nat.beq (cl k x) (cl k y)) (tb p (ei x y))) (prs k p l)
def star (N n v : ℕ) (T : List ℕ) : Bool :=
  and (asc T) (T.all fun t => and (not (Nat.beq t v)) (and (Nat.blt t N) (tb n (ei v t))))

def ok1 (k p2 p3 p4 : ℕ) : Tag → ℕ → ℕ → Bool
  | .d v T, p, n => and (Nat.blt v (3 * k + 1)) (and (tb p (zi v))
      (and (Nat.beq T.length (bp p2 p3 p4 v)) (star (3 * k + 1) n v T)))
  | .D v T, _, n => and (Nat.blt v (3 * k + 1))
      (and (Nat.beq T.length (bp p2 p3 p4 v + 1)) (star (3 * k + 1) n v T))
  | .Z, p, _ => (List.range k).all fun i => tb p (zi (k + 1 + i))
  | .p v P0 P1 P2, p, n => and (Nat.blt v (3 * k + 1)) (and (tb n (zi v))
      (and (and (Nat.beq P0.length k) (and (Nat.beq P1.length k) (Nat.beq P2.length k)))
      (and (Nat.beq (mask (v :: (P0 ++ (P1 ++ P2))) + 1) (Nat.pow 2 (3 * k + 1)))
      (and (prs k p P0) (and (prs k p P1) (prs k p P2))))))

def okF (k p2 p3 p4 : ℕ) : TF → F → Bool
  | .one t, .one p n => ok1 k p2 p3 p4 t p n
  | .app a b, .app c d => and (okF k p2 p3 p4 a c) (okF k p2 p3 p4 b d)
  | _, _ => false

/-! ### Counterexamples on positions -/

/-- A counterexample to the rooted statement, laid out on the positions `0 … 3k`. -/
structure Cex {α : Type*} (F : SimpleGraph α) (Y Z : Finset α) (k p2 p3 p4 : ℕ) (f : ℕ → α) : Prop where
  small : 3 * k + 1 ≤ 16
  inj : ∀ i < 3 * k + 1, ∀ j < 3 * k + 1, f i = f j → i = j
  mem : ∀ i < 3 * k + 1, f i ∈ Y
  surj : ∀ y ∈ Y, ∃ i < 3 * k + 1, f i = y
  ind : ∀ i < 3 * k + 1, ∀ j < 3 * k + 1, cl k i = cl k j → ¬ F.Adj (f i) (f j)
  deg : ∀ i < 3 * k + 1, deg F Y (f i) + (if f i ∈ Z then 0 else 1) ≤ bp p2 p3 p4 i
  hz : ∃ i < k, f (k + 1 + i) ∈ Z
  no : ∀ z ∈ Z, ¬ ∃ d, Equit F (Y.erase z) 3 k d

/-- there is no counterexample with class size `k` and `x₂, x₃, x₄` at positions `p2, p3, p4` -/
def NoCex.{u} (k p2 p3 p4 : ℕ) : Prop :=
  ∀ (α : Type u) (F : SimpleGraph α) (Y Z : Finset α) (f : ℕ → α), ¬ Cex F Y Z k p2 p3 p4 f

theorem tb_testBit {m i : ℕ} (h : tb m i = true) : m.testBit i = true := by
  have h : (m >>> i) &&& 1 = 1 := Nat.eq_of_beq_eq_true h
  rw [Nat.testBit, Nat.and_comm, h]; rfl

theorem mem_of_mask : ∀ {l : List ℕ} {i : ℕ}, (mask l).testBit i = true → i ∈ l
  | [], i, h => by simp [mask] at h
  | x :: l, i, h => by
    have h : (2 ^ x ||| mask l).testBit i = true := h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · simp at h; simp [h]
    · exact List.mem_cons_of_mem _ (mem_of_mask h)

theorem nodup_of_asc : ∀ {l : List ℕ}, asc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [asc, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, nodup_of_asc h.2⟩
    have := h.1 x hx
    simp [Nat.blt] at this

section
variable {α : Type*} {G : SimpleGraph α} {Y Z : Finset α} {k p2 p3 p4 : ℕ} {f : ℕ → α}

/-- the assignment defined by a graph -/
noncomputable def asg (G : SimpleGraph α) (Z : Finset α) (f : ℕ → α) (i : ℕ) : Bool :=
  if (i - 1) / 16 = (i - 1) % 16 then decide (f ((i - 1) / 16) ∈ Z)
  else decide (G.Adj (f ((i - 1) / 16)) (f ((i - 1) % 16)))

theorem asg_zi {v : ℕ} (hv : v < 16) : asg G Z f (zi v) = decide (f v ∈ Z) := by
  have h1 : (zi v - 1) / 16 = v := by unfold zi; omega
  have h2 : (zi v - 1) % 16 = v := by unfold zi; omega
  rw [asg, h1, h2, if_pos rfl]

theorem asg_ei {x y : ℕ} (hx : x < 16) (hy : y < 16) (h : x ≠ y) :
    asg G Z f (ei x y) = decide (G.Adj (f x) (f y)) := by
  unfold ei
  cases e : Nat.blt x y
  · have h1 : (16 * y + x + 1 - 1) / 16 = y := by omega
    have h2 : (16 * y + x + 1 - 1) % 16 = x := by omega
    rw [cond_false, asg, h1, h2, if_neg h.symm]
    exact decide_eq_decide.2 (G.adj_comm _ _)
  · have h1 : (16 * x + y + 1 - 1) / 16 = x := by omega
    have h2 : (16 * x + y + 1 - 1) % 16 = y := by omega
    rw [cond_true, asg, h1, h2, if_neg h]

theorem blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  unfold Nat.blt at h; exact Nat.le_of_ble_eq_true h

/-- a star clause: some listed neighbour is missing, unless the degree is large -/
theorem star_sound (h : Cex G Y Z k p2 p3 p4 f) {n v : ℕ} {T : List ℕ}
    (hv : v < 3 * k + 1) (hT : star (3 * k + 1) n v T = true) :
    (∃ i, n.testBit i = true ∧ asg G Z f i = false) ∨ T.length ≤ deg G Y (f v) := by
  rw [star, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨h1, h2⟩ := hT
  have h2 : ∀ t ∈ T, t ≠ v ∧ t < 3 * k + 1 ∧ n.testBit (ei v t) = true := fun t ht => by
    have := h2 t ht
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨Nat.ne_of_beq_eq_false this.1, blt_lt this.2.1, tb_testBit this.2.2⟩
  have hs := h.small
  by_cases hall : ∀ t ∈ T, G.Adj (f v) (f t)
  · right
    have hinj : Set.InjOn f (T.toFinset : Set ℕ) := fun a ha b hb e =>
      h.inj a (h2 a (List.mem_toFinset.1 (mem_coe.1 ha))).2.1 b
        (h2 b (List.mem_toFinset.1 (mem_coe.1 hb))).2.1 e
    rw [← List.toFinset_card_of_nodup (nodup_of_asc h1), ← card_image_of_injOn hinj]
    refine card_le_card fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
    have ht := List.mem_toFinset.1 ht
    exact mem_filter.2 ⟨h.mem t (h2 t ht).2.1, hall t ht⟩
  · left
    push Not at hall
    obtain ⟨t, ht, hn⟩ := hall
    obtain ⟨a, b, c⟩ := h2 t ht
    exact ⟨_, c, by rw [asg_ei (by omega) (by omega) a.symm]; exact decide_eq_false hn⟩

theorem prs_sound (h : Cex G Y Z k p2 p3 p4 f) {p : ℕ}
    (hno : ∀ i, p.testBit i = true → asg G Z f i = false) :
    ∀ {l : List ℕ}, prs k p l = true → l.Nodup → (∀ x ∈ l, x < 3 * k + 1) →
      ∀ x ∈ l, ∀ y ∈ l, ¬ G.Adj (f x) (f y)
  | [], _, _, _, x, hx, _, _ => by simp at hx
  | a :: l, hp, hd, hl, x, hx, y, hy => by
    rw [prs, Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨hal, hd⟩ := List.nodup_cons.1 hd
    have hs := h.small
    have ha := hl a List.mem_cons_self
    have key : ∀ y ∈ l, ¬ G.Adj (f a) (f y) := fun y hy => by
      have hyl := hl y (List.mem_cons_of_mem _ hy)
      have := hp.1 y hy
      rw [Bool.or_eq_true] at this
      rcases this with e | e
      · exact h.ind a ha y hyl (Nat.eq_of_beq_eq_true e)
      · have := hno _ (tb_testBit e)
        rw [asg_ei (x := a) (y := y) (by omega) (by omega) (fun e => hal (e ▸ hy))] at this
        exact of_decide_eq_false this
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · rw [ex, ey]; exact fun hh => hh.ne rfl
    · rw [ex]; exact key y hy'
    · rw [ey]; exact fun hh => key x hx' hh.symm
    · exact prs_sound h hno hp.2 hd (fun x hx => hl x (List.mem_cons_of_mem _ hx)) x hx' y hy'

theorem part_sound (h : Cex G Y Z k p2 p3 p4 f) {v : ℕ} {P0 P1 P2 : List ℕ} (hv : v < 3 * k + 1)
    (hvZ : f v ∈ Z) (l0 : P0.length = k) (l1 : P1.length = k) (l2 : P2.length = k)
    (hm : mask (v :: (P0 ++ (P1 ++ P2))) + 1 = 2 ^ (3 * k + 1))
    (hi : ∀ P, P = P0 ∨ P = P1 ∨ P = P2 → P.Nodup → (∀ x ∈ P, x < 3 * k + 1) →
      ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj (f x) (f y)) : False := by
  set M := v :: (P0 ++ (P1 ++ P2)) with hM
  have hcov : ∀ i < 3 * k + 1, i ∈ M := fun i hi => mem_of_mask (by
    rw [show mask M = 2 ^ (3 * k + 1) - 1 by omega, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi)
  have hlen : M.length = 3 * k + 1 := by simp [hM, l0, l1, l2]; omega
  have hsub : range (3 * k + 1) ⊆ M.toFinset := fun i hi =>
    List.mem_toFinset.2 (hcov i (mem_range.1 hi))
  have hcle : M.toFinset.card ≤ (range (3 * k + 1)).card := by
    rw [card_range, ← hlen]; exact List.toFinset_card_le _
  have heq := eq_of_subset_of_card_le hsub hcle
  have hnd : M.Nodup := by
    have : M.toFinset.card = Multiset.card (M : Multiset ℕ) := by
      rw [← heq, card_range, Multiset.coe_card, hlen]
    exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 this)
  have hlt : ∀ i ∈ M, i < 3 * k + 1 := fun i hi => by
    have : i ∈ range (3 * k + 1) := heq ▸ List.mem_toFinset.2 hi
    exact mem_range.1 this
  rw [hM, List.nodup_cons, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨nv, n0, ⟨n1, n2, n12⟩, n012⟩ := hnd
  simp only [hM, List.mem_cons, List.mem_append] at hlt hcov nv n012
  have t0 : ∀ x ∈ P0, x < 3 * k + 1 := fun x hx => hlt x (by tauto)
  have t1 : ∀ x ∈ P1, x < 3 * k + 1 := fun x hx => hlt x (by tauto)
  have t2 : ∀ x ∈ P2, x < 3 * k + 1 := fun x hx => hlt x (by tauto)
  have i0 := hi P0 (by tauto) n0 t0
  have i1 := hi P1 (by tauto) n1 t1
  have i2 := hi P2 (by tauto) n2 t2
  set d : α → ℕ := fun y => if ∃ x ∈ P0, f x = y then 0 else if ∃ x ∈ P1, f x = y then 1 else 2 with hd
  have d0 : ∀ x ∈ P0, d (f x) = 0 := fun x hx => if_pos ⟨x, hx, rfl⟩
  have d1 : ∀ x ∈ P1, d (f x) = 1 := fun x hx => by
    rw [hd]; dsimp only
    rw [if_neg, if_pos ⟨x, hx, rfl⟩]
    rintro ⟨x', hx', e⟩
    exact n012 x' hx' x (Or.inl hx) (h.inj _ (t0 _ hx') _ (t1 _ hx) e)
  have d2 : ∀ x ∈ P2, d (f x) = 2 := fun x hx => by
    rw [hd]; dsimp only
    rw [if_neg, if_neg]
    · rintro ⟨x', hx', e⟩
      exact n12 x' hx' x hx (h.inj _ (t1 _ hx') _ (t2 _ hx) e)
    · rintro ⟨x', hx', e⟩
      exact n012 x' hx' x (Or.inr hx) (h.inj _ (t0 _ hx') _ (t2 _ hx) e)
  have cover : ∀ y ∈ Y.erase (f v), (∃ x ∈ P0, f x = y) ∨ (∃ x ∈ P1, f x = y) ∨ ∃ x ∈ P2, f x = y := by
    intro y hy
    obtain ⟨hyv, hy⟩ := mem_erase.1 hy
    obtain ⟨i, hi, rfl⟩ := h.surj y hy
    rcases hcov i hi with e | e | e | e
    · exact absurd (by rw [e]) hyv
    · exact Or.inl ⟨i, e, rfl⟩
    · exact Or.inr (Or.inl ⟨i, e, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, e, rfl⟩)
  have size : ∀ (P : List ℕ) (j : ℕ), P.Nodup → P.length = k → (∀ x ∈ P, x < 3 * k + 1) →
      (∀ x ∈ P, x ≠ v) → (∀ x ∈ P, d (f x) = j) → (∀ y ∈ Y.erase (f v), d y = j → ∃ x ∈ P, f x = y) →
      (cls (Y.erase (f v)) d j).card = k := by
    intro P j hnd hl hlt hne hc hs
    have : cls (Y.erase (f v)) d j = P.toFinset.image f := by
      ext y
      rw [mem_cls, mem_image]
      constructor
      · rintro ⟨hy, e⟩
        obtain ⟨x, hx, e⟩ := hs y hy e
        exact ⟨x, List.mem_toFinset.2 hx, e⟩
      · rintro ⟨x, hx, rfl⟩
        have hx := List.mem_toFinset.1 hx
        exact ⟨mem_erase.2 ⟨fun e => hne x hx (h.inj _ (hlt x hx) _ hv e), h.mem x (hlt x hx)⟩, hc x hx⟩
    rw [this, card_image_of_injOn, List.toFinset_card_of_nodup hnd, hl]
    exact fun a ha b hb e => h.inj a (hlt a (List.mem_toFinset.1 (mem_coe.1 ha))) b
      (hlt b (List.mem_toFinset.1 (mem_coe.1 hb))) e
  refine h.no (f v) hvZ ⟨d, fun y hy => ?_, fun a ha b hb hab e => ?_, fun i hi => ?_⟩
  · rcases cover y hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [d0 x hx]; omega
    · rw [d1 x hx]; omega
    · rw [d2 x hx]; omega
  · rcases cover a ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases cover b hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact i0 x hx y hy hab
    · rw [d0 x hx, d1 y hy] at e; omega
    · rw [d0 x hx, d2 y hy] at e; omega
    · rw [d1 x hx, d0 y hy] at e; omega
    · exact i1 x hx y hy hab
    · rw [d1 x hx, d2 y hy] at e; omega
    · rw [d2 x hx, d0 y hy] at e; omega
    · rw [d2 x hx, d1 y hy] at e; omega
    · exact i2 x hx y hy hab
  · have sel : ∀ y ∈ Y.erase (f v), (d y = 0 → ∃ x ∈ P0, f x = y) ∧ (d y = 1 → ∃ x ∈ P1, f x = y) ∧
        (d y = 2 → ∃ x ∈ P2, f x = y) := fun y hy => by
      rcases cover y hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [d0 x hx]; exact ⟨fun _ => ⟨x, hx, rfl⟩, fun e => absurd e (by omega), fun e => absurd e (by omega)⟩
      · rw [d1 x hx]; exact ⟨fun e => absurd e (by omega), fun _ => ⟨x, hx, rfl⟩, fun e => absurd e (by omega)⟩
      · rw [d2 x hx]; exact ⟨fun e => absurd e (by omega), fun e => absurd e (by omega), fun _ => ⟨x, hx, rfl⟩⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact size P0 0 n0 l0 t0 (fun x hx e => nv (Or.inl (e ▸ hx))) d0 fun y hy => (sel y hy).1
    · exact size P1 1 n1 l1 t1 (fun x hx e => nv (Or.inr (Or.inl (e ▸ hx)))) d1 fun y hy => (sel y hy).2.1
    · exact size P2 2 n2 l2 t2 (fun x hx e => nv (Or.inr (Or.inr (e ▸ hx)))) d2 fun y hy => (sel y hy).2.2

/-- **A counterexample satisfies every clause whose tag is accepted.** -/
theorem sat_of_ok (h : Cex G Y Z k p2 p3 p4 f) {t : Tag} {p n : ℕ}
    (ht : ok1 k p2 p3 p4 t p n = true) : Sat (asg G Z f) p n := by
  have hs := h.small
  cases t with
  | d v T =>
    simp only [ok1, Bool.and_eq_true] at ht
    obtain ⟨a1, a2, a3, a4⟩ := ht
    have hv := blt_lt a1
    by_cases hZ : f v ∈ Z
    · exact ⟨_, Or.inl ⟨tb_testBit a2, by rw [asg_zi (by omega)]; exact decide_eq_true hZ⟩⟩
    rcases star_sound h hv a4 with ⟨i, b1, b2⟩ | b
    · exact ⟨i, Or.inr ⟨b1, b2⟩⟩
    · have := h.deg v hv
      rw [if_neg hZ, ← Nat.eq_of_beq_eq_true a3] at this
      omega
  | D v T =>
    simp only [ok1, Bool.and_eq_true] at ht
    obtain ⟨a1, a3, a4⟩ := ht
    have hv := blt_lt a1
    rcases star_sound h hv a4 with ⟨i, b1, b2⟩ | b
    · exact ⟨i, Or.inr ⟨b1, b2⟩⟩
    · have := h.deg v hv
      have a3 := Nat.eq_of_beq_eq_true a3
      omega
  | Z =>
    obtain ⟨i, hi, hZ⟩ := h.hz
    have := List.all_eq_true.1 ht i (List.mem_range.2 hi)
    exact ⟨_, Or.inl ⟨tb_testBit this, by rw [asg_zi (by omega)]; exact decide_eq_true hZ⟩⟩
  | p v P0 P1 P2 =>
    simp only [ok1, Bool.and_eq_true] at ht
    obtain ⟨a1, a2, ⟨l0, l1, l2⟩, a3, q0, q1, q2⟩ := ht
    have hv := blt_lt a1
    by_contra hns
    have hno : ∀ i, p.testBit i = true → asg G Z f i = false := fun i hi => by
      cases e : asg G Z f i
      · rfl
      · exact absurd ⟨i, Or.inl ⟨hi, e⟩⟩ hns
    have hvZ : f v ∈ Z := by
      by_contra hZ
      exact hns ⟨_, Or.inr ⟨tb_testBit a2, by rw [asg_zi (by omega)]; exact decide_eq_false hZ⟩⟩
    refine part_sound h hv hvZ (Nat.eq_of_beq_eq_true l0) (Nat.eq_of_beq_eq_true l1)
      (Nat.eq_of_beq_eq_true l2) (Nat.eq_of_beq_eq_true a3) ?_
    rintro P (rfl | rfl | rfl) hd hl
    · exact prs_sound h hno q0 hd hl
    · exact prs_sound h hno q1 hd hl
    · exact prs_sound h hno q2 hd hl

theorem holds_of_ok (h : Cex G Y Z k p2 p3 p4 f) : ∀ (tf : TF) (c : F),
    okF k p2 p3 p4 tf c = true → c.Holds (asg G Z f)
  | .one _, .one _ _, ht => sat_of_ok h ht
  | .app a b, .app c d, ht => by
    rw [okF, Bool.and_eq_true] at ht
    exact ⟨holds_of_ok h a c ht.1, holds_of_ok h b d ht.2⟩
  | .one _, .app _ _, ht => by simp [okF] at ht
  | .app _ _, .one _ _, ht => by simp [okF] at ht

end

/-- **Certificate ⇒ graph statement.** -/
theorem noCex_of.{u} {k p2 p3 p4 : ℕ} (tf : TF) (c : F) (h : okF k p2 p3 p4 tf c = true)
    (hc : ∀ a, ¬ c.Holds a) : NoCex.{u} k p2 p3 p4 :=
  fun _ _ _ _ _ hx => hc _ (holds_of_ok hx tf c h)

open Lean Elab Command in
/-- `cert_tags nm k p2 p3 p4 cnf "f.tag"` adds `nm.tags : TF` and
`nm.ok : okF k p2 p3 p4 nm.tags cnf = true`, evaluated by the kernel. -/
elab "cert_tags " nm:ident k:num p2:num p3:num p4:num c:ident t:str : command => liftCoreM do
  let N := mkRawNatLit
  let lst (l : List Nat) : Expr := l.foldr (fun x e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (N x) e)
    (.app (mkConst ``List.nil [0]) (mkConst ``Nat))
  let kk := k.getNat
  let ls ← IO.FS.lines t.getString
  let tags := ls.map fun s =>
    let w := (s.splitOn " ").filterMap String.toNat?
    let r := w.drop 1
    Expr.app (mkConst ``TF.one) <| match w.headD 0 with
    | 0 => mkApp2 (mkConst ``Tag.d) (N (r.headD 0)) (lst (r.drop 1))
    | 1 => mkApp2 (mkConst ``Tag.D) (N (r.headD 0)) (lst (r.drop 1))
    | 2 => mkConst ``Tag.Z
    | _ => let q := r.drop 1
      mkApp4 (mkConst ``Tag.p) (N (r.headD 0)) (lst (q.take kk)) (lst ((q.drop kk).take kk)) (lst (q.drop (2 * kk)))
  let rec go (fuel lo hi : Nat) : Expr := match fuel with
    | 0 => default
    | fuel + 1 => if hi ≤ lo + 1 then tags[lo]! else
      let mid := (lo + hi) / 2; mkApp2 (mkConst ``TF.app) (go fuel lo mid) (go fuel mid hi)
  let base := (← getCurrNamespace) ++ nm.getId
  let cc ← realizeGlobalConstNoOverload c
  addDecl <| .defnDecl { name := base ++ `tags, levelParams := [], type := mkConst ``TF, value := go 64 0 tags.size, hints := .abbrev, safety := .safe }
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkAppN (mkConst ``okF) #[mkNatLit kk, mkNatLit p2.getNat, mkNatLit p3.getNat, mkNatLit p4.getNat, mkConst (base ++ `tags), mkConst cc])
    (mkConst ``Bool.true)
  addDecl <| .thmDecl { name := base ++ `ok, levelParams := [], type := ty, value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }

end CliqueFactors.Cert

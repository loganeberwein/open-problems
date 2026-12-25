import CliqueFactors.Two.Reduction
import CliqueFactors.Two.Balance
import CliqueFactors.Two.PermAvoid
import Mathlib.Algebra.BigOperators.Fin

/-!
# The rooted statement for `m = 4` and every class size

The proof of `M4-ALL-R-PROOF.md`: if the rooted statement holds for class size `k - 1` and
`k ≥ 3`, it holds for class size `k`. Section numbers refer to that file.
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {x2 x3 x4 : α} {k : ℕ}

/-- a state: `Y` split into independent sets of sizes `k + 1, k, k` -/
structure St (F : SimpleGraph α) (Y : Finset α) (k : ℕ) (A V W : Finset α) : Prop where
  iA : Ind F A
  iV : Ind F V
  iW : Ind F W
  sA : A ⊆ Y
  sV : V ⊆ Y
  sW : W ⊆ Y
  dAV : Disjoint A V
  dAW : Disjoint A W
  dVW : Disjoint V W
  cA : A.card = k + 1
  cV : V.card = k
  cW : W.card = k

/-- `Y - z` splits into three independent `k`-sets -/
def Sol4 (F : SimpleGraph α) (Y : Finset α) (k : ℕ) (z : α) : Prop :=
  ∃ P Q R : Finset α, Ind F P ∧ Ind F Q ∧ Ind F R ∧ P ⊆ Y.erase z ∧ Q ⊆ Y.erase z ∧
    R ⊆ Y.erase z ∧ Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧ P.card = k ∧ Q.card = k ∧
    R.card = k

/-- a counterexample to the rooted statement -/
structure Cx (F : SimpleGraph α) (Y Z : Finset α) (x2 x3 x4 : α) (k : ℕ) : Prop where
  h23 : x2 ≠ x3
  h24 : x2 ≠ x4
  h34 : x3 ≠ x4
  hZ : Z ⊆ Y
  hZne : Z.Nonempty
  hdeg : ∀ v ∈ Y, deg F Y v + (if v ∈ Z then 0 else 1) ≤ bd4 x2 x3 x4 v
  cY : Y.card = 3 * k + 1
  no : ∀ z ∈ Z, ¬ Sol4 F Y k z

variable {A V W : Finset α}

theorem St.swap (s : St F Y k A V W) : St F Y k A W V :=
  ⟨s.iA, s.iW, s.iV, s.sA, s.sW, s.sV, s.dAW, s.dAV, s.dVW.symm, s.cA, s.cW, s.cV⟩

theorem St.cover (s : St F Y k A V W) (cY : Y.card = 3 * k + 1) : A ∪ V ∪ W = Y := by
  refine eq_of_subset_of_card_le (union_subset (union_subset s.sA s.sV) s.sW) ?_
  rw [card_union_of_disjoint (disjoint_union_left.2 ⟨s.dAW, s.dVW⟩),
    card_union_of_disjoint s.dAV, s.cA, s.cV, s.cW, cY]
  omega

/-! ### degrees -/

theorem Cx.le (h : Cx F Y Z x2 x3 x4 k) {v : α} (hv : v ∈ Y) {S : Finset α}
    (hS : ∀ u ∈ S, u ∈ Y ∧ F.Adj v u) :
    S.card + (if v ∈ Z then 0 else 1) ≤ bd4 x2 x3 x4 v := by
  refine le_trans (Nat.add_le_add_right ?_ _) (h.hdeg v hv)
  exact card_le_card fun u hu => mem_filter.2 (hS u hu)

/-- `v` is one of the three vertices with a larger bound -/
def Hi (x2 x3 x4 v : α) : Prop := v = x2 ∨ v = x3 ∨ v = x4

theorem bd4_le5 (v : α) : bd4 x2 x3 x4 v ≤ 5 := by unfold bd4; split_ifs <;> omega

theorem bd4_le4 {v : α} (hv : v ≠ x2) : bd4 x2 x3 x4 v ≤ 4 := by
  unfold bd4; rw [if_neg hv]; split_ifs <;> omega

theorem bd4_low {v : α} (hv : ¬ Hi x2 x3 x4 v) : bd4 x2 x3 x4 v = 3 := by
  unfold Hi at hv
  unfold bd4
  rw [if_neg (fun e => hv (.inl e)), if_neg]
  exact fun e => hv (.inr e)

theorem Cx.one (h : Cx F Y Z x2 x3 x4 k) {v a : α} (hv : v ∈ Y) (hvZ : v ∉ Z)
    (hl : ¬ Hi x2 x3 x4 v) (ha : a ∈ Y ∧ F.Adj v a) {b c : α} (hb : b ∈ Y ∧ F.Adj v b)
    (hc : c ∈ Y ∧ F.Adj v c) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  have := h.le hv (S := {a, b, c}) (by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption)
  rw [if_neg hvZ, bd4_low hl, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc] at this
  omega

/-! ### section 0 -/

theorem Cx.notA (h : Cx F Y Z x2 x3 x4 k) (s : St F Y k A V W) {z : α} (hz : z ∈ Z) : z ∉ A := by
  intro hzA
  refine h.no z hz ⟨A.erase z, V, W, s.iA.sub (erase_subset _ _), s.iV, s.iW,
    erase_subset_erase _ s.sA, ?_, ?_, s.dAV.mono_left (erase_subset _ _),
    s.dAW.mono_left (erase_subset _ _), s.dVW, ?_, s.cV, s.cW⟩
  · exact fun v hv => mem_erase.2 ⟨fun e => disjoint_left.1 s.dAV hzA (e ▸ hv), s.sV hv⟩
  · exact fun v hv => mem_erase.2 ⟨fun e => disjoint_left.1 s.dAW hzA (e ▸ hv), s.sW hv⟩
  · rw [card_erase_of_mem hzA, s.cA]; omega

/-- `Y - z` solved from three sets that avoid `z` -/
theorem Cx.kill (h : Cx F Y Z x2 x3 x4 k) {z : α} (hz : z ∈ Z) {P Q R : Finset α}
    (iP : Ind F P) (iQ : Ind F Q) (iR : Ind F R) (sP : P ⊆ Y) (sQ : Q ⊆ Y) (sR : R ⊆ Y)
    (zP : z ∉ P) (zQ : z ∉ Q) (zR : z ∉ R) (d1 : Disjoint P Q) (d2 : Disjoint P R)
    (d3 : Disjoint Q R) (c1 : P.card = k) (c2 : Q.card = k) (c3 : R.card = k) : False :=
  h.no z hz ⟨P, Q, R, iP, iQ, iR, subset_erase.2 ⟨sP, zP⟩, subset_erase.2 ⟨sQ, zQ⟩,
    subset_erase.2 ⟨sR, zR⟩, d1, d2, d3, c1, c2, c3⟩

/-! ### exchanges -/

/-- remove `z` from a set and put `y` in -/
noncomputable def ex (P : Finset α) (z y : α) : Finset α := insert y (P.erase z)

theorem mem_ex {P : Finset α} {z y v : α} : v ∈ ex P z y ↔ v = y ∨ (v ≠ z ∧ v ∈ P) := by
  simp [ex]

theorem card_ex {P : Finset α} {z y : α} (hz : z ∈ P) (hy : y ∉ P) : (ex P z y).card = P.card := by
  rw [ex, card_insert_of_notMem (fun c => hy (mem_of_mem_erase c)), card_erase_of_mem hz]
  have := card_pos.2 ⟨z, hz⟩
  omega

theorem ind_ex {P : Finset α} {z y : α} (hP : Ind F P) (hy : ∀ u ∈ P, F.Adj y u → u = z) :
    Ind F (ex P z y) :=
  (hP.sub (erase_subset _ _)).ins fun u hu c => (mem_erase.1 hu).1 (hy u (mem_erase.1 hu).2 c)

theorem sub_ex {P : Finset α} {z y : α} (sP : P ⊆ Y) (hy : y ∈ Y) : ex P z y ⊆ Y := by
  intro v hv
  rcases mem_ex.1 hv with rfl | ⟨-, hv⟩
  · exact hy
  · exact sP hv

/-! ### section 1, Lemma A -/

/-- both exchanges `x, y` into `V` and a shift from `A` -/
theorem Cx.drop2 (h : Cx F Y Z x2 x3 x4 k) (s : St F Y k A V W) {z y y' v : α} (hv : v ∈ Z)
    (hvV : v ∈ V) (hz : z ∈ V) (hvz : v ≠ z) (hy : y ∈ A) (hy' : y' ∈ A) (hyy : y ≠ y')
    (sy : ∀ u ∈ V, F.Adj y u → u = z) (sy' : ∀ u ∈ V, F.Adj y' u → u = z)
    (zA : ∀ a ∈ A, F.Adj z a → a = y ∨ a = y') : False := by
  have nAV := disjoint_left.1 s.dAV
  have nAW := disjoint_left.1 s.dAW
  have nVW := disjoint_left.1 s.dVW
  set P := (insert y (insert y' (V.erase z))).erase v with hP
  set Q := insert z ((A.erase y).erase y') with hQ
  have ay : ¬ F.Adj y y' := s.iA y hy y' hy'
  have iP : Ind F P := by
    refine Ind.sub ?_ (erase_subset _ _)
    refine Ind.ins (Ind.ins (s.iV.sub (erase_subset _ _)) fun u hu c => ?_) fun u hu c => ?_
    · exact (mem_erase.1 hu).1 (sy' u (mem_erase.1 hu).2 c)
    · rcases mem_insert.1 hu with rfl | hu
      · exact ay c
      · exact (mem_erase.1 hu).1 (sy u (mem_erase.1 hu).2 c)
  have iQ : Ind F Q := by
    refine Ind.ins (s.iA.sub ((erase_subset _ _).trans (erase_subset _ _))) fun u hu c => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hu
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    rcases zA u h4 c with e | e
    · exact h3 e
    · exact h1 e
  have hzA : z ∉ A := fun c => nAV c hz
  have hyV : y ∉ V := nAV hy
  have hy'V : y' ∉ V := nAV hy'
  have cP : P.card = k := by
    rw [hP, card_erase_of_mem, card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hz,
      s.cV]
    · have : 0 < k := s.cV ▸ card_pos.2 ⟨z, hz⟩
      omega
    · exact fun c => hy'V (mem_of_mem_erase c)
    · exact fun c => (mem_insert.1 c).elim hyy fun c => hyV (mem_of_mem_erase c)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hvz, hvV⟩))
  have cQ : Q.card = k := by
    rw [hQ, card_insert_of_notMem, card_erase_of_mem, card_erase_of_mem hy]
    · have : 1 < A.card := one_lt_card.2 ⟨y, hy, y', hy', hyy⟩
      have := s.cA
      omega
    · exact mem_erase.2 ⟨hyy.symm, hy'⟩
    · exact fun c => hzA (mem_of_mem_erase (mem_of_mem_erase c))
  have sP : P ⊆ Y := by
    intro u hu
    simp only [hP, mem_erase, mem_insert] at hu
    rcases hu.2 with rfl | rfl | ⟨-, hu⟩
    exacts [s.sA hy, s.sA hy', s.sV hu]
  have sQ : Q ⊆ Y := by
    intro u hu
    simp only [hQ, mem_erase, mem_insert] at hu
    rcases hu with rfl | ⟨-, -, hu⟩
    exacts [s.sV hz, s.sA hu]
  have vA : v ∉ A := fun c => nAV c hvV
  refine h.kill hv iP iQ s.iW sP sQ s.sW (notMem_erase _ _) ?_ (nVW hvV) ?_ ?_ ?_ cP cQ s.cW
  · simp only [hQ, mem_insert, mem_erase]
    exact fun c => c.elim hvz fun c => vA c.2.2
  · rw [disjoint_left]
    intro u hu
    simp only [hP, hQ, mem_erase, mem_insert] at hu ⊢
    rcases hu.2 with rfl | rfl | ⟨hne, hu⟩
    · exact fun c => c.elim (fun e => hzA (e ▸ hy)) fun c => c.2.1 rfl
    · exact fun c => c.elim (fun e => hzA (e ▸ hy')) fun c => c.1 rfl
    · exact fun c => c.elim hne fun c => nAV c.2.2 hu
  · rw [disjoint_left]
    intro u hu
    simp only [hP, mem_erase, mem_insert] at hu
    rcases hu.2 with rfl | rfl | ⟨-, hu⟩
    exacts [nAW hy, nAW hy', nVW hu]
  · rw [disjoint_left]
    intro u hu
    simp only [hQ, mem_erase, mem_insert] at hu
    rcases hu with rfl | ⟨-, -, hu⟩
    exacts [nVW hz, nAW hu]

/-- the neighbours of `y` in `P` -/
noncomputable def nbr (F : SimpleGraph α) (P : Finset α) (y : α) : Finset α := P.filter (F.Adj y)

theorem mem_nbr {P : Finset α} {y z : α} : z ∈ nbr F P y ↔ z ∈ P ∧ F.Adj y z := mem_filter

/-- `z` is the only neighbour of `y` in `P` -/
def Solo (F : SimpleGraph α) (P : Finset α) (y z : α) : Prop := nbr F P y = {z}

theorem Solo.mem {P : Finset α} {y z : α} (h : Solo F P y z) : z ∈ P ∧ F.Adj y z :=
  mem_nbr.1 (h.symm ▸ mem_singleton_self z)

theorem Solo.only {P : Finset α} {y z : α} (h : Solo F P y z) : ∀ u ∈ P, F.Adj y u → u = z :=
  fun u hu c => mem_singleton.1 (h ▸ mem_nbr.2 ⟨hu, c⟩)

/-- counting solo partners: if each vertex of `P` is solo for at most one vertex of `A` and the
vertex `u` of `P` for none, then `A` has two vertices with two neighbours in `P` -/
theorem solo_count {A P : Finset α} {k : ℕ} (cA : A.card = k + 1) (cP : P.card = k)
    (some : ∀ y ∈ A, (nbr F P y).Nonempty)
    (uniq : ∀ z ∈ P, ∀ y ∈ A, ∀ y' ∈ A, Solo F P y z → Solo F P y' z → y = y')
    {u : α} (hu : u ∈ P) (hun : ∀ y ∈ A, ¬ Solo F P y u) :
    2 ≤ (A.filter fun y => 1 < (nbr F P y).card).card ∧
      (P.filter fun z => ∀ y ∈ A, ¬ Solo F P y z).card + 1 ≤
        (A.filter fun y => 1 < (nbr F P y).card).card := by
  set B := A.filter fun y => 1 < (nbr F P y).card with hB
  set N := P.filter fun z => ∀ y ∈ A, ¬ Solo F P y z with hN
  have hmap : (A \ B).card ≤ (P \ N).card := by
    have ex1 : ∀ y ∈ A \ B, ∃ z, Solo F P y z := by
      intro y hy
      obtain ⟨hyA, hyB⟩ := mem_sdiff.1 hy
      have h1 : (nbr F P y).card = 1 := by
        have h2 := card_pos.2 (some y hyA)
        have h3 : ¬ 1 < (nbr F P y).card := fun c => hyB (mem_filter.2 ⟨hyA, c⟩)
        omega
      exact card_eq_one.1 h1
    choose! f hf using ex1
    refine card_le_card_of_injOn f (fun y hy => ?_) (fun y hy y' hy' e => ?_)
    · refine mem_sdiff.2 ⟨(hf y hy).mem.1, fun c => ?_⟩
      exact (mem_filter.1 c).2 y (mem_sdiff.1 hy).1 (hf y hy)
    · exact uniq _ (hf y hy).mem.1 y (mem_sdiff.1 hy).1 y' (mem_sdiff.1 hy').1 (hf y hy)
        (e ▸ hf y' hy')
  have h1 := card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset _ _)
  have h2 := card_sdiff_add_card_eq_card (show N ⊆ P from filter_subset _ _)
  have h3 : 0 < N.card := card_pos.2 ⟨u, mem_filter.2 ⟨hu, hun⟩⟩
  omega

/-- the facts common to both cases of Lemma A -/
structure Both (F : SimpleGraph α) (Y Z A V W : Finset α) : Prop where
  nV : ∀ y ∈ A, (nbr F V y).Nonempty
  nW : ∀ y ∈ A, (nbr F W y).Nonempty
  nZ : ∀ y ∈ A, y ∉ Z

/-- `deg y ≥` neighbours in `V` plus neighbours in `W` -/
theorem Cx.split (h : Cx F Y Z x2 x3 x4 k) (s : St F Y k A V W) {y : α} (hy : y ∈ A)
    (hyZ : y ∉ Z) : (nbr F V y).card + (nbr F W y).card + 1 ≤ bd4 x2 x3 x4 y := by
  have := h.le (s.sA hy) (S := nbr F V y ∪ nbr F W y) (by
    intro u hu
    rcases mem_union.1 hu with c | c <;> obtain ⟨c1, c2⟩ := mem_nbr.1 c
    exacts [⟨s.sV c1, c2⟩, ⟨s.sW c1, c2⟩])
  have d : Disjoint (nbr F V y) (nbr F W y) :=
    s.dVW.mono (filter_subset _ _) (filter_subset _ _)
  rwa [card_union_of_disjoint d, if_neg hyZ] at this

/-- a vertex with two neighbours in one of two nonempty-neighbourhood classes is high -/
theorem Cx.two_hi (h : Cx F Y Z x2 x3 x4 k) (s : St F Y k A V W) (b : Both F Y Z A V W) {y : α}
    (hy : y ∈ A) (h2 : 1 < (nbr F V y).card) : Hi x2 x3 x4 y := by
  by_contra hl
  have := h.split s hy (b.nZ y hy)
  rw [bd4_low hl] at this
  have := card_pos.2 (b.nW y hy)
  omega

/-- a normal solo vertex with a neighbour in the other class sees only one vertex of `A` -/
theorem Cx.solo_normal (h : Cx F Y Z x2 x3 x4 k) (s : St F Y k A V W) {z w y y' : α}
    (hz : z ∈ V) (hzZ : z ∉ Z) (hl : ¬ Hi x2 x3 x4 z) (hw : w ∈ W) (hzw : F.Adj z w)
    (hy : y ∈ A) (hy' : y' ∈ A) (a : F.Adj z y) (a' : F.Adj z y') : y = y' :=
  h.one (s.sV hz) hzZ hl ⟨s.sW hw, hzw⟩ ⟨s.sA hy, a⟩ ⟨s.sA hy', a'⟩
    (fun e => disjoint_left.1 s.dAW hy (e ▸ hw)) (fun e => disjoint_left.1 s.dAW hy' (e ▸ hw))

/-- a solo vertex other than `x₂` with a neighbour in the other class, whose `A`-neighbours are
not just `y, y'`, sees at most one of them: at most two neighbours in `A` -/
theorem Cx.two_in_A (h : Cx F Y Z x2 x3 x4 k) (s : St F Y k A V W) {z w y y' : α}
    (hz : z ∈ V) (hzZ : z ∉ Z) (hz2 : z ≠ x2) (hw : w ∈ W) (hzw : F.Adj z w)
    (hy : y ∈ A) (hy' : y' ∈ A) (hne : y ≠ y') (a : F.Adj z y) (a' : F.Adj z y') :
    ∀ u ∈ A, F.Adj z u → u = y ∨ u = y' := by
  intro u hu c
  by_contra hcon
  rw [not_or] at hcon
  have hwA : w ∉ A := fun c => disjoint_left.1 s.dAW c hw
  have := h.le (s.sV hz) (S := {w, y, y', u}) (by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [⟨s.sW hw, hzw⟩, ⟨s.sA hy, a⟩, ⟨s.sA hy', a'⟩, ⟨s.sA hu, c⟩])
  rw [if_neg hzZ, card_insert_of_notMem, card_insert_of_notMem, card_pair (Ne.symm hcon.2)] at this
  · have := bd4_le4 (x3 := x3) (x4 := x4) hz2
    omega
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne, Ne.symm hcon.1⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => hwA (e ▸ hy), fun e => hwA (e ▸ hy'), fun e => hwA (e ▸ hu)⟩

/-- 1A: both size-`k` classes meet `Z` -/
theorem Cx.both_meet (h : Cx F Y Z x2 x3 x4 k) (hk : 3 ≤ k) (s : St F Y k A V W)
    (b : Both F Y Z A V W) {v w : α} (hv : v ∈ Z) (hvV : v ∈ V) (hw : w ∈ Z) (hwW : w ∈ W) :
    False := by
  -- the facts about one of the two classes
  have side : ∀ P Q : Finset α, St F Y k A P Q → Both F Y Z A P Q → ∀ p ∈ Z, p ∈ P →
      ∀ q ∈ Z, q ∈ Q →
      (∀ z ∈ P, ∀ y ∈ A, Solo F P y z → z ∉ Z ∧ ∃ t ∈ Q, F.Adj z t) ∧
      (x2 ∉ P → (∀ z ∈ P, ∀ y ∈ A, ∀ y' ∈ A, Solo F P y z → Solo F P y' z → y = y') ∧
        2 ≤ (A.filter fun y => 1 < (nbr F P y).card).card ∧
        (P.filter fun z => ∀ y ∈ A, ¬ Solo F P y z).card + 1 ≤
          (A.filter fun y => 1 < (nbr F P y).card).card) := by
    intro P Q s b p hp hpP q hq hqQ
    have nAP := disjoint_left.1 s.dAV
    have nAQ := disjoint_left.1 s.dAW
    have nPQ := disjoint_left.1 s.dVW
    have solo_out : ∀ z ∈ P, ∀ y ∈ A, Solo F P y z → z ∉ Z := by
      intro z hz y hy so hzZ
      have hzA : z ∉ A := fun c => nAP c hz
      refine h.kill hzZ (P := A.erase y) (Q := ex P z y) (R := Q)
        (s.iA.sub (erase_subset _ _)) (ind_ex s.iV so.only) s.iW
        ((erase_subset _ _).trans s.sA) (sub_ex s.sV (s.sA hy)) s.sW
        (fun c => hzA (mem_of_mem_erase c)) ?_ (nPQ hz) ?_ (s.dAW.mono_left (erase_subset _ _))
        ?_ ?_ ?_ s.cW
      · rw [mem_ex]
        exact fun c => c.elim (fun e => hzA (e ▸ hy)) fun c => c.1 rfl
      · rw [disjoint_left]
        intro u hu c
        obtain ⟨u1, u2⟩ := mem_erase.1 hu
        rcases mem_ex.1 c with c | c
        · exact u1 c
        · exact nAP u2 c.2
      · rw [disjoint_left]
        intro u hu
        rcases mem_ex.1 hu with rfl | hu
        · exact nAQ hy
        · exact nPQ hu.2
      · rw [card_erase_of_mem hy, s.cA]; omega
      · rw [card_ex hz (nAP hy), s.cV]
    have solo_nb : ∀ z ∈ P, ∀ y ∈ A, Solo F P y z → ∃ t ∈ Q, F.Adj z t := by
      intro z hz y hy so
      by_contra hno
      push Not at hno
      have hzZ := solo_out z hz y hy so
      have hzq : z ≠ q := fun e => nPQ hz (e ▸ hqQ)
      have hqA : q ∉ A := fun c => nAQ c hqQ
      have hzA : z ∉ A := fun c => nAP c hz
      refine h.kill hq (P := A.erase y) (Q := ex P z y) (R := ex Q q z)
        (s.iA.sub (erase_subset _ _)) (ind_ex s.iV so.only)
        (ind_ex s.iW fun u hu c => (hno u hu c).elim)
        ((erase_subset _ _).trans s.sA) (sub_ex s.sV (s.sA hy)) (sub_ex s.sW (s.sV hz))
        (fun c => hqA (mem_of_mem_erase c)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [mem_ex]
        exact fun c => c.elim (fun e => hqA (e ▸ hy)) fun c => nPQ c.2 hqQ
      · rw [mem_ex]
        exact fun c => c.elim (fun e => hzq e.symm) fun c => c.1 rfl
      · rw [disjoint_left]
        intro u hu c
        obtain ⟨u1, u2⟩ := mem_erase.1 hu
        rcases mem_ex.1 c with c | c
        · exact u1 c
        · exact nAP u2 c.2
      · rw [disjoint_left]
        intro u hu c
        obtain ⟨u1, u2⟩ := mem_erase.1 hu
        rcases mem_ex.1 c with c | c
        · exact hzA (c ▸ u2)
        · exact nAQ u2 c.2
      · rw [disjoint_left]
        intro u hu c
        rcases mem_ex.1 hu with rfl | hu <;> rcases mem_ex.1 c with c | c
        · exact hzA (c ▸ hy)
        · exact nAQ hy c.2
        · exact hu.1 c
        · exact nPQ hu.2 c.2
      · rw [card_erase_of_mem hy, s.cA]; omega
      · rw [card_ex hz (nAP hy), s.cV]
      · rw [card_ex hqQ (nPQ hz), s.cW]
    refine ⟨fun z hz y hy so => ⟨solo_out z hz y hy so, solo_nb z hz y hy so⟩, fun h2P => ?_⟩
    have uniq : ∀ z ∈ P, ∀ y ∈ A, ∀ y' ∈ A, Solo F P y z → Solo F P y' z → y = y' := by
      intro z hz y hy y' hy' so so'
      by_contra hne
      have hzZ := solo_out z hz y hy so
      obtain ⟨t, ht, hzt⟩ := solo_nb z hz y hy so
      have hz2 : z ≠ x2 := fun e => h2P (e ▸ hz)
      have zA := h.two_in_A s hz hzZ hz2 ht hzt hy hy' hne so.mem.2.symm so'.mem.2.symm
      exact h.drop2 s hp hpP hz (fun e => hzZ (e ▸ hp)) hy hy' hne so.only so'.only zA
    exact ⟨uniq, solo_count s.cA s.cV b.nV uniq hpP fun y hy so =>
      solo_out p hpP y hy so hp⟩
  have sv := side V W s b v hv hvV w hw hwW
  have b' : Both F Y Z A W V := ⟨b.nW, b.nV, b.nZ⟩
  have sw := side W V s.swap b' w hw hwW v hv hvV
  set BV := A.filter fun y => 1 < (nbr F V y).card with hBV
  set BW := A.filter fun y => 1 < (nbr F W y).card with hBW
  have hiV : ∀ y ∈ BV, Hi x2 x3 x4 y := fun y hy =>
    h.two_hi s b (mem_filter.1 hy).1 (mem_filter.1 hy).2
  have hiW : ∀ y ∈ BW, Hi x2 x3 x4 y := fun y hy =>
    h.two_hi s.swap b' (mem_filter.1 hy).1 (mem_filter.1 hy).2
  have inter : ∀ y ∈ BV, y ∈ BW → y = x2 := by
    intro y hy hy'
    by_contra hne
    have := h.split s (mem_filter.1 hy).1 (b.nZ y (mem_filter.1 hy).1)
    have := bd4_le4 (x3 := x3) (x4 := x4) hne
    have := (mem_filter.1 hy).2
    have := (mem_filter.1 hy').2
    omega
  -- the argument when `x₂` is in neither of `V`, `W`, or in one of them
  have finish : ∀ (P Q : Finset α), St F Y k A P Q →
      (∀ z ∈ P, ∀ y ∈ A, Solo F P y z → z ∉ Z ∧ ∃ t ∈ Q, F.Adj z t) →
      (∀ z ∈ P, ∀ y ∈ A, ∀ y' ∈ A, Solo F P y z → Solo F P y' z → y = y') →
      (P.filter fun z => ∀ y ∈ A, ¬ Solo F P y z).card ≤ 1 → x2 ∉ P →
      ∀ g g' : α, g ∈ A → g' ∈ A → g ≠ g' → Hi x2 x3 x4 g → Hi x2 x3 x4 g' →
      (∀ t, Hi x2 x3 x4 t → t ∈ P → t = g ∨ t = g' → False) →
      (∀ u ∈ P, Hi x2 x3 x4 u → u ∈ A) → 1 < (nbr F P g).card → False := by
    intro P Q s so uq non h2P g g' hg hg' hgg hig hig' _ hiA h2
    have : ∃ z ∈ nbr F P g, ¬ (∀ y ∈ A, ¬ Solo F P y z) := by
      by_contra hcon
      push Not at hcon
      have : (nbr F P g).card ≤ 1 := by
        refine le_trans (card_le_card fun z hz => ?_) non
        exact mem_filter.2 ⟨(mem_nbr.1 hz).1, hcon z hz⟩
      omega
    obtain ⟨z, hz, hs⟩ := this
    push Not at hs
    obtain ⟨y, hy, soy⟩ := hs
    obtain ⟨hzP, hgz⟩ := mem_nbr.1 hz
    obtain ⟨hzZ, t, ht, hzt⟩ := so z hzP y hy soy
    have hzl : ¬ Hi x2 x3 x4 z := fun c => disjoint_left.1 s.dAV (hiA z hzP c) hzP
    have e : y = g := h.solo_normal s hzP hzZ hzl ht hzt hy hg soy.mem.2.symm hgz.symm
    have := congrArg card soy
    rw [e, card_singleton] at this
    omega
  have x34 : ∀ t, t = x3 ∨ t = x4 → Hi x2 x3 x4 t := fun t e => .inr e
  by_cases h2V : x2 ∈ V
  · -- 1.8
    have h2W : x2 ∉ W := disjoint_left.1 s.dVW h2V
    obtain ⟨uq, two, non⟩ := sw.2 h2W
    have h2A : x2 ∉ A := fun c => disjoint_left.1 s.dAV c h2V
    have sub : BW ⊆ {x3, x4} := fun y hy => by
      rcases hiW y hy with e | e | e
      · exact absurd (e ▸ (mem_filter.1 hy).1) h2A
      · simp [e]
      · simp [e]
    have eq : BW = {x3, x4} := eq_of_subset_of_card_le sub (by rw [card_pair h.h34]; exact two)
    have m3 : x3 ∈ BW := eq ▸ mem_insert_self _ _
    have m4 : x4 ∈ BW := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have non1 : (W.filter fun z => ∀ y ∈ A, ¬ Solo F W y z).card ≤ 1 := by
      have c2 : BW.card = 2 := by rw [eq, card_pair h.h34]
      change _ + 1 ≤ BW.card at non
      omega
    refine finish W V s.swap sw.1 uq non1 h2W x3 x4 (mem_filter.1 m3).1 (mem_filter.1 m4).1 h.h34
      (x34 _ (.inl rfl)) (x34 _ (.inr rfl)) ?_ ?_ (mem_filter.1 m3).2
    · intro t ht htW e
      rcases e with rfl | rfl
      · exact disjoint_left.1 s.dAW (mem_filter.1 m3).1 htW
      · exact disjoint_left.1 s.dAW (mem_filter.1 m4).1 htW
    · intro u hu c
      rcases c with e | e | e
      · exact absurd (e ▸ hu) h2W
      · exact e ▸ (mem_filter.1 m3).1
      · exact e ▸ (mem_filter.1 m4).1
  by_cases h2W : x2 ∈ W
  · obtain ⟨uq, two, non⟩ := sv.2 h2V
    have h2A : x2 ∉ A := fun c => disjoint_left.1 s.dAW c h2W
    have sub : BV ⊆ {x3, x4} := fun y hy => by
      rcases hiV y hy with e | e | e
      · exact absurd (e ▸ (mem_filter.1 hy).1) h2A
      · simp [e]
      · simp [e]
    have eq : BV = {x3, x4} := eq_of_subset_of_card_le sub (by rw [card_pair h.h34]; exact two)
    have m3 : x3 ∈ BV := eq ▸ mem_insert_self _ _
    have m4 : x4 ∈ BV := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have non1 : (V.filter fun z => ∀ y ∈ A, ¬ Solo F V y z).card ≤ 1 := by
      have c2 : BV.card = 2 := by rw [eq, card_pair h.h34]
      change _ + 1 ≤ BV.card at non
      omega
    refine finish V W s sv.1 uq non1 h2V x3 x4 (mem_filter.1 m3).1 (mem_filter.1 m4).1 h.h34
      (x34 _ (.inl rfl)) (x34 _ (.inr rfl)) ?_ ?_ (mem_filter.1 m3).2
    · intro t ht htV e
      rcases e with rfl | rfl
      · exact disjoint_left.1 s.dAV (mem_filter.1 m3).1 htV
      · exact disjoint_left.1 s.dAV (mem_filter.1 m4).1 htV
    · intro u hu c
      rcases c with e | e | e
      · exact absurd (e ▸ hu) h2V
      · exact e ▸ (mem_filter.1 m3).1
      · exact e ▸ (mem_filter.1 m4).1
  -- 1.7
  obtain ⟨uqV, twoV, nonV⟩ := sv.2 h2V
  obtain ⟨uqW, twoW, nonW⟩ := sw.2 h2W
  change 2 ≤ BV.card at twoV
  change 2 ≤ BW.card at twoW
  change _ + 1 ≤ BV.card at nonV
  have unionle : (BV ∪ BW).card ≤ 3 := by
    refine le_trans (card_le_card (t := {x2, x3, x4}) fun y hy => ?_) card_le_three
    have : Hi x2 x3 x4 y := (mem_union.1 hy).elim (hiV y) (hiW y)
    rcases this with e | e | e <;> simp [e]
  have interle : (BV ∩ BW).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    rw [inter a (mem_inter.1 ha).1 (mem_inter.1 ha).2,
      inter b (mem_inter.1 hb).1 (mem_inter.1 hb).2]
  have sum := card_union_add_card_inter BV BW
  have cV2 : BV.card = 2 := by omega
  have cW2 : BW.card = 2 := by omega
  have u3 : BV ∪ BW = {x2, x3, x4} := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · have : Hi x2 x3 x4 y := (mem_union.1 hy).elim (hiV y) (hiW y)
      rcases this with e | e | e <;> simp [e]
    · have : ({x2, x3, x4} : Finset α).card ≤ 3 := card_le_three
      omega
  have i1 : (BV ∩ BW).card = 1 := by omega
  obtain ⟨t, ht⟩ := card_eq_one.1 i1
  have htm : t ∈ BV ∩ BW := ht ▸ mem_singleton_self t
  have htx : t = x2 := inter t (mem_inter.1 htm).1 (mem_inter.1 htm).2
  have m2 : x2 ∈ BV := htx ▸ (mem_inter.1 htm).1
  have all : ∀ u, Hi x2 x3 x4 u → u ∈ A := by
    intro u hu
    have : u ∈ BV ∪ BW := by
      rw [u3]; rcases hu with e | e | e <;> simp [e]
    rcases mem_union.1 this with c | c <;> exact (mem_filter.1 c).1
  obtain ⟨g, hg, hg2⟩ := exists_mem_ne (show 1 < BV.card by omega) x2
  refine finish V W s sv.1 uqV (by omega) h2V x2 g (all _ (.inl rfl)) (mem_filter.1 hg).1
    (Ne.symm hg2) (.inl rfl) (hiV g hg) ?_ (fun u _ c => all u c) (mem_filter.1 m2).2
  intro t ht htV e
  rcases e with rfl | rfl
  · exact h2V htV
  · exact disjoint_left.1 s.dAV (mem_filter.1 hg).1 htV

/-- 1B: only `U` meets `Z`, and `w₁ ∈ W` has no neighbour in `U` -/
theorem Cx.one_meets (h : Cx F Y Z x2 x3 x4 k) (hk : 3 ≤ k) {U : Finset α} (s : St F Y k A U W)
    (b : Both F Y Z A U W) {u v1 : α} (hu : u ∈ Z) (huU : u ∈ U) (hv : v1 ∈ W)
    (hv0 : ∀ t ∈ U, ¬ F.Adj v1 t) (hWZ : ∀ t ∈ W, t ∉ Z) : False := by
  have nAU := disjoint_left.1 s.dAV
  have nAW := disjoint_left.1 s.dAW
  have nUW := disjoint_left.1 s.dVW
  have hvA : v1 ∉ A := fun c => nAW c hv
  have hvU : v1 ∉ U := fun c => nUW c hv
  have huA : u ∉ A := fun c => nAU c huU
  have huW : u ∉ W := nUW huU
  -- 1.9
  have w_nb : ∀ z ∈ W, ∀ y ∈ A, Solo F W y z → ∃ t ∈ U, F.Adj z t := by
    intro z hz y hy so
    by_contra hno
    push Not at hno
    have hzA : z ∉ A := fun c => nAW c hz
    have hzU : z ∉ U := fun c => nUW c hz
    have huz : u ≠ z := fun e => huW (e ▸ hz)
    refine h.kill hu (P := A.erase y) (Q := ex W z y) (R := ex U u z)
      (s.iA.sub (erase_subset _ _)) (ind_ex s.iW so.only)
      (ind_ex s.iV fun t ht c => (hno t ht c).elim)
      ((erase_subset _ _).trans s.sA) (sub_ex s.sW (s.sA hy)) (sub_ex s.sV (s.sW hz))
      (fun c => huA (mem_of_mem_erase c)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mem_ex]
      exact fun c => c.elim (fun e => huA (e ▸ hy)) fun c => huW c.2
    · rw [mem_ex]
      exact fun c => c.elim huz fun c => c.1 rfl
    · rw [disjoint_left]
      intro t ht c
      obtain ⟨t1, t2⟩ := mem_erase.1 ht
      rcases mem_ex.1 c with c | c
      · exact t1 c
      · exact nAW t2 c.2
    · rw [disjoint_left]
      intro t ht c
      obtain ⟨t1, t2⟩ := mem_erase.1 ht
      rcases mem_ex.1 c with c | c
      · exact hzA (c ▸ t2)
      · exact nAU t2 c.2
    · rw [disjoint_left]
      intro t ht c
      rcases mem_ex.1 ht with rfl | ht <;> rcases mem_ex.1 c with c | c
      · exact hzA (c ▸ hy)
      · exact nAU hy c.2
      · exact ht.1 c
      · exact nUW c.2 ht.2
    · rw [card_erase_of_mem hy, s.cA]; omega
    · rw [card_ex hz (nAW hy), s.cW]
    · rw [card_ex huU hzU, s.cV]
  have v_solo : ∀ y ∈ A, ¬ Solo F W y v1 := by
    intro y hy so
    obtain ⟨t, ht, c⟩ := w_nb v1 hv y hy so
    exact hv0 t ht c
  -- 1.10
  have w_drop : ∀ z ∈ W, ∀ y ∈ A, ∀ y' ∈ A, y ≠ y' → Solo F W y z → Solo F W y' z →
      (∀ a ∈ A, F.Adj z a → a = y ∨ a = y') → False := by
    intro z hz y hy y' hy' hyy so so' zA
    have hvz : v1 ≠ z := fun e => v_solo y hy (e ▸ so)
    have hzA : z ∉ A := fun c => nAW c hz
    set P := (insert y (insert y' (W.erase z))).erase v1 with hP
    set Q := ex U u v1 with hQ
    set R := insert z ((A.erase y).erase y') with hR
    have ay : ¬ F.Adj y y' := s.iA y hy y' hy'
    have iP : Ind F P := by
      refine Ind.sub ?_ (erase_subset _ _)
      refine Ind.ins (Ind.ins (s.iW.sub (erase_subset _ _)) fun t ht c => ?_) fun t ht c => ?_
      · exact (mem_erase.1 ht).1 (so'.only t (mem_erase.1 ht).2 c)
      · rcases mem_insert.1 ht with rfl | ht
        · exact ay c
        · exact (mem_erase.1 ht).1 (so.only t (mem_erase.1 ht).2 c)
    have iQ : Ind F Q := ind_ex s.iV fun t ht c => (hv0 t ht c).elim
    have iR : Ind F R := by
      refine Ind.ins (s.iA.sub ((erase_subset _ _).trans (erase_subset _ _))) fun t ht c => ?_
      obtain ⟨h1, h2⟩ := mem_erase.1 ht
      obtain ⟨h3, h4⟩ := mem_erase.1 h2
      rcases zA t h4 c with e | e
      · exact h3 e
      · exact h1 e
    have cP : P.card = k := by
      rw [hP, card_erase_of_mem, card_insert_of_notMem, card_insert_of_notMem,
        card_erase_of_mem hz, s.cW]
      · omega
      · exact fun c => nAW hy' (mem_of_mem_erase c)
      · exact fun c => (mem_insert.1 c).elim hyy fun c => nAW hy (mem_of_mem_erase c)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hvz, hv⟩))
    have cQ : Q.card = k := by rw [hQ, card_ex huU hvU, s.cV]
    have cR : R.card = k := by
      rw [hR, card_insert_of_notMem, card_erase_of_mem, card_erase_of_mem hy]
      · have : 1 < A.card := one_lt_card.2 ⟨y, hy, y', hy', hyy⟩
        have := s.cA
        omega
      · exact mem_erase.2 ⟨hyy.symm, hy'⟩
      · exact fun c => hzA (mem_of_mem_erase (mem_of_mem_erase c))
    have sP : P ⊆ Y := by
      intro t ht
      simp only [hP, mem_erase, mem_insert] at ht
      rcases ht.2 with rfl | rfl | ⟨-, ht⟩
      exacts [s.sA hy, s.sA hy', s.sW ht]
    have sR : R ⊆ Y := by
      intro t ht
      simp only [hR, mem_erase, mem_insert] at ht
      rcases ht with rfl | ⟨-, -, ht⟩
      exacts [s.sW hz, s.sA ht]
    refine h.kill hu iP iQ iR sP (sub_ex s.sV (s.sW hv)) sR ?_ ?_ ?_ ?_ ?_ ?_ cP cQ cR
    · simp only [hP, mem_erase, mem_insert]
      rintro ⟨-, c | c | ⟨-, c⟩⟩
      exacts [huA (c ▸ hy), huA (c ▸ hy'), huW c]
    · rw [hQ, mem_ex]
      exact fun c => c.elim (fun e => huW (e ▸ hv)) fun c => c.1 rfl
    · simp only [hR, mem_erase, mem_insert]
      exact fun c => c.elim (fun e => huW (e ▸ hz)) fun c => huA c.2.2
    · rw [disjoint_left]
      intro t ht c
      simp only [hP, mem_erase, mem_insert] at ht
      rcases mem_ex.1 c with c | c
      · exact ht.1 c
      · rcases ht.2 with rfl | rfl | ⟨-, ht⟩
        exacts [nAU hy c.2, nAU hy' c.2, nUW c.2 ht]
    · rw [disjoint_left]
      intro t ht c
      simp only [hP, mem_erase, mem_insert] at ht
      simp only [hR, mem_erase, mem_insert] at c
      rcases ht.2 with rfl | rfl | ⟨hne, ht⟩
      · exact c.elim (fun e => hzA (e ▸ hy)) fun c => c.2.1 rfl
      · exact c.elim (fun e => hzA (e ▸ hy')) fun c => c.1 rfl
      · exact c.elim hne fun c => nAW c.2.2 ht
    · rw [disjoint_left]
      intro t ht c
      simp only [hR, mem_erase, mem_insert] at c
      rcases mem_ex.1 ht with rfl | ht
      · exact c.elim hvz fun c => hvA c.2.2
      · exact c.elim (fun e => nUW ht.2 (e ▸ hz)) fun c => nAU c.2.2 ht.2
  set BW := A.filter fun y => 1 < (nbr F W y).card with hBW
  set BU := A.filter fun y => 1 < (nbr F U y).card with hBU
  have b' : Both F Y Z A W U := ⟨b.nW, b.nV, b.nZ⟩
  have hiW : ∀ y ∈ BW, Hi x2 x3 x4 y := fun y hy =>
    h.two_hi s.swap b' (mem_filter.1 hy).1 (mem_filter.1 hy).2
  have hiU : ∀ y ∈ BU, Hi x2 x3 x4 y := fun y hy =>
    h.two_hi s b (mem_filter.1 hy).1 (mem_filter.1 hy).2
  -- 1.11
  have h2W : x2 ∈ W := by
    by_contra h2W
    have uq : ∀ z ∈ W, ∀ y ∈ A, ∀ y' ∈ A, Solo F W y z → Solo F W y' z → y = y' := by
      intro z hz y hy y' hy' so so'
      by_contra hne
      obtain ⟨t, ht, hzt⟩ := w_nb z hz y hy so
      have hz2 : z ≠ x2 := fun e => h2W (e ▸ hz)
      exact w_drop z hz y hy y' hy' hne so so'
        (h.two_in_A s.swap hz (hWZ z hz) hz2 ht hzt hy hy' hne so.mem.2.symm so'.mem.2.symm)
    obtain ⟨two, non⟩ := solo_count s.cA s.cW b.nW uq hv v_solo
    set N := W.filter fun z => ∀ y ∈ A, ¬ Solo F W y z with hN
    change 2 ≤ BW.card at two
    change N.card + 1 ≤ BW.card at non
    have v1N : v1 ∈ N := mem_filter.2 ⟨hv, v_solo⟩
    have sub3 : BW ⊆ {x2, x3, x4} := fun y hy => by
      rcases hiW y hy with e | e | e <;> simp [e]
    have le3 : BW.card ≤ 3 := (card_le_card sub3).trans card_le_three
    have WnZ : ∀ z ∈ W, z ∉ Z := hWZ
    -- a solo neighbour of a vertex with two neighbours is high and has a second `A`-neighbour
    have solo_nbr : ∀ g ∈ BW, ∀ z ∈ nbr F W g, z ∉ N →
        Hi x2 x3 x4 z ∧ ∃ y ∈ A, y ≠ g ∧ Solo F W y z := by
      intro g hg z hz hzN
      obtain ⟨hzW, hgz⟩ := mem_nbr.1 hz
      have : ∃ y ∈ A, Solo F W y z := by
        by_contra c
        push Not at c
        exact hzN (mem_filter.2 ⟨hzW, c⟩)
      obtain ⟨y, hy, so⟩ := this
      have hyg : y ≠ g := by
        intro e
        have := congrArg card so
        rw [e, card_singleton] at this
        have := (mem_filter.1 hg).2
        omega
      refine ⟨?_, y, hy, hyg, so⟩
      by_contra hl
      obtain ⟨t, ht, hzt⟩ := w_nb z hzW y hy so
      exact hyg (h.solo_normal s.swap hzW (WnZ z hzW) hl ht hzt hy (mem_filter.1 hg).1
        so.mem.2.symm hgz.symm)
    rcases (show BW.card = 3 ∨ BW.card = 2 by omega) with c3 | c2
    · have eq : BW = {x2, x3, x4} := eq_of_subset_of_card_le sub3 (by
        have : ({x2, x3, x4} : Finset α).card ≤ 3 := card_le_three
        omega)
      have allA : ∀ t, Hi x2 x3 x4 t → t ∈ A := by
        intro t ht
        have : t ∈ BW := by rw [eq]; rcases ht with e | e | e <;> simp [e]
        exact (mem_filter.1 this).1
      have WnH : ∀ z ∈ W, ¬ Hi x2 x3 x4 z := fun z hz c => nAW (allA z c) hz
      have sub : ∀ g ∈ BW, nbr F W g ⊆ N := by
        intro g hg z hz
        by_contra c
        exact WnH z (mem_nbr.1 hz).1 (solo_nbr g hg z hz c).1
      have N2 : N.card ≤ 2 := by omega
      have m : ∀ t, t = x2 ∨ t = x3 ∨ t = x4 → t ∈ BW := fun t ht => by
        rw [eq]; rcases ht with e | e | e <;> simp [e]
      have eqN : ∀ g ∈ BW, nbr F W g = N := fun g hg =>
        eq_of_subset_of_card_le (sub g hg) (by have := (mem_filter.1 hg).2; omega)
      have m2 := m x2 (.inl rfl)
      have m3 := m x3 (.inr (.inl rfl))
      have m4 := m x4 (.inr (.inr rfl))
      have : 0 < N.card := card_pos.2 ⟨v1, v1N⟩
      have N1 : 1 < N.card := by
        have := (mem_filter.1 m2).2
        rw [eqN x2 m2] at this
        exact this
      obtain ⟨z, hzN, hzv⟩ := exists_mem_ne N1 v1
      have zW : z ∈ W := (mem_filter.1 hzN).1
      have adj : ∀ g ∈ BW, g ∈ A ∧ F.Adj z g := fun g hg => by
        have : z ∈ nbr F W g := (eqN g hg).symm ▸ hzN
        exact ⟨(mem_filter.1 hg).1, (mem_nbr.1 this).2.symm⟩
      have := h.le (s.sW zW) (S := {x2, x3, x4}) (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [⟨s.sA (adj _ m2).1, (adj _ m2).2⟩, ⟨s.sA (adj _ m3).1, (adj _ m3).2⟩,
          ⟨s.sA (adj _ m4).1, (adj _ m4).2⟩])
      rw [if_neg (WnZ z zW), bd4_low (WnH z zW),
        card_insert_of_notMem (by simp [h.h23, h.h24]), card_pair h.h34] at this
      omega
    · have N1 : N = {v1} := by
        refine eq_singleton_iff_unique_mem.2 ⟨v1N, fun z hz => ?_⟩
        exact card_le_one.1 (show N.card ≤ 1 by omega) z hz v1 v1N
      obtain ⟨g, g', hgg, eq⟩ := card_eq_two.1 c2
      have mg : g ∈ BW := eq ▸ mem_insert_self _ _
      have mg' : g' ∈ BW := eq ▸ mem_insert_of_mem (mem_singleton_self _)
      -- the third high vertex
      obtain ⟨t, htg, htg', only⟩ : ∃ t, t ≠ g ∧ t ≠ g' ∧
          ∀ z, Hi x2 x3 x4 z → z ≠ g → z ≠ g' → z = t := by
        have c3 : ({x2, x3, x4} : Finset α).card = 3 := by
          rw [card_insert_of_notMem (by simp [h.h23, h.h24]), card_pair h.h34]
        have : (({x2, x3, x4} : Finset α) \ {g, g'}).card = 1 := by
          rw [card_sdiff_of_subset (eq ▸ sub3), c3, card_pair hgg]
        obtain ⟨t, ht⟩ := card_eq_one.1 this
        have mt : t ∈ ({x2, x3, x4} : Finset α) \ {g, g'} := ht ▸ mem_singleton_self t
        have mt' := (mem_sdiff.1 mt).2
        simp only [mem_insert, mem_singleton, not_or] at mt'
        refine ⟨t, mt'.1, mt'.2, fun z hz z1 z2 => ?_⟩
        have : z ∈ ({x2, x3, x4} : Finset α) \ {g, g'} := by
          refine mem_sdiff.2 ⟨?_, by simp [z1, z2]⟩
          rcases hz with e | e | e <;> simp [e]
        rw [ht] at this
        exact mem_singleton.1 this
      have nbrs : ∀ a ∈ BW, a = g ∨ a = g' →
          t ∈ W ∧ F.Adj a t ∧ (∃ y ∈ A, y ≠ a ∧ Solo F W y t) ∧ Hi x2 x3 x4 t := by
        intro a ha ea
        obtain ⟨z, hz, hzv⟩ := exists_mem_ne (mem_filter.1 ha).2 v1
        have hzN : z ∉ N := by rw [N1]; simpa using hzv
        obtain ⟨hi, y, hy, hya, so⟩ := solo_nbr a ha z hz hzN
        have zW := (mem_nbr.1 hz).1
        have zt : z = t := by
          refine only z hi (fun e => ?_) (fun e => ?_)
          · exact nAW (mem_filter.1 mg).1 (e ▸ zW)
          · exact nAW (mem_filter.1 mg').1 (e ▸ zW)
        exact zt ▸ ⟨zW, (mem_nbr.1 hz).2, ⟨y, hy, hya, so⟩, hi⟩
      obtain ⟨tW, gt, ⟨y, hy, hyg, so⟩, hit⟩ := nbrs g mg (.inl rfl)
      obtain ⟨-, g't, -, -⟩ := nbrs g' mg' (.inr rfl)
      have hyg' : y ≠ g' := by
        intro e
        have := congrArg card so
        rw [e, card_singleton] at this
        have := (mem_filter.1 mg').2
        omega
      have ht2 : t ≠ x2 := fun e => h2W (e ▸ tW)
      obtain ⟨t', ht', htt'⟩ := w_nb t tW y hy so
      have t'A : t' ∉ A := fun c => nAU c ht'
      have := h.le (s.sW tW) (S := {t', y, g, g'}) (by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        exacts [⟨s.sV ht', htt'⟩, ⟨s.sA hy, so.mem.2.symm⟩,
          ⟨s.sA (mem_filter.1 mg).1, gt.symm⟩, ⟨s.sA (mem_filter.1 mg').1, g't.symm⟩])
      rw [if_neg (WnZ t tW), card_insert_of_notMem, card_insert_of_notMem, card_pair hgg] at this
      · have := bd4_le4 (x3 := x3) (x4 := x4) ht2
        omega
      · simp [hyg, hyg']
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun e => t'A (e ▸ hy), fun e => t'A (e ▸ (mem_filter.1 mg).1),
          fun e => t'A (e ▸ (mem_filter.1 mg').1)⟩
  have h2A : x2 ∉ A := fun c => nAW c h2W
  have h2U : x2 ∉ U := fun c => nUW c h2W
  -- 1.13
  have u_out : ∀ z ∈ U, ∀ y ∈ A, Solo F U y z → z ∉ Z := by
    intro z hz y hy so hzZ
    have hzA : z ∉ A := fun c => nAU c hz
    refine h.kill hzZ (P := A.erase y) (Q := ex U z y) (R := W)
      (s.iA.sub (erase_subset _ _)) (ind_ex s.iV so.only) s.iW
      ((erase_subset _ _).trans s.sA) (sub_ex s.sV (s.sA hy)) s.sW
      (fun c => hzA (mem_of_mem_erase c)) ?_ (nUW hz) ?_ (s.dAW.mono_left (erase_subset _ _))
      ?_ ?_ ?_ s.cW
    · rw [mem_ex]
      exact fun c => c.elim (fun e => hzA (e ▸ hy)) fun c => c.1 rfl
    · rw [disjoint_left]
      intro t ht c
      obtain ⟨t1, t2⟩ := mem_erase.1 ht
      rcases mem_ex.1 c with c | c
      · exact t1 c
      · exact nAU t2 c.2
    · rw [disjoint_left]
      intro t ht
      rcases mem_ex.1 ht with rfl | ht
      · exact nAW hy
      · exact nUW ht.2
    · rw [card_erase_of_mem hy, s.cA]; omega
    · rw [card_ex hz (nAU hy), s.cV]
  have u_free : ∀ z ∈ U, ∀ y ∈ A, Solo F U y z → (∀ t ∈ W, ¬ F.Adj z t) →
      (y = x3 ∨ y = x4) ∧ 1 < (nbr F W y).card := by
    intro z hz y hy so hzW
    have hzZ := u_out z hz y hy so
    have huz : u ≠ z := fun e => hzZ (e ▸ hu)
    have hzA : z ∉ A := fun c => nAU c hz
    have hzW' : z ∉ W := nUW hz
    have adj : F.Adj y v1 := by
      by_contra hyv
      refine h.kill hu (P := A.erase y) (Q := ex W v1 z) (R := insert v1 (ex (U.erase u) z y))
        (s.iA.sub (erase_subset _ _)) (ind_ex s.iW fun t ht c => (hzW t ht c).elim) ?_
        ((erase_subset _ _).trans s.sA) (sub_ex s.sW (s.sV hz)) ?_
        (fun c => huA (mem_of_mem_erase c)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · refine Ind.ins (ind_ex (s.iV.sub (erase_subset _ _)) fun t ht c =>
          so.only t (mem_of_mem_erase ht) c) fun t ht c => ?_
        rcases mem_ex.1 ht with rfl | ht
        · exact hyv c.symm
        · exact hv0 t (mem_of_mem_erase ht.2) c
      · intro t ht
        rcases mem_insert.1 ht with rfl | ht
        · exact s.sW hv
        · exact sub_ex ((erase_subset _ _).trans s.sV) (s.sA hy) ht
      · rw [mem_ex]
        exact fun c => c.elim huz fun c => huW c.2
      · rw [mem_insert, mem_ex]
        rintro (c | c | ⟨-, c⟩)
        exacts [huW (c ▸ hv), huA (c ▸ hy), (mem_erase.1 c).1 rfl]
      · rw [disjoint_left]
        intro t ht c
        obtain ⟨t1, t2⟩ := mem_erase.1 ht
        rcases mem_ex.1 c with c | c
        · exact hzA (c ▸ t2)
        · exact nAW t2 c.2
      · rw [disjoint_left]
        intro t ht c
        obtain ⟨t1, t2⟩ := mem_erase.1 ht
        rcases mem_insert.1 c with c | c
        · exact hvA (c ▸ t2)
        rcases mem_ex.1 c with c | c
        · exact t1 c
        · exact nAU t2 (mem_of_mem_erase c.2)
      · rw [disjoint_left]
        intro t ht c
        rcases mem_insert.1 c with c | c
        · rcases mem_ex.1 ht with e | e
          · exact hzW' (e ▸ c ▸ hv)
          · exact e.1 c
        rcases mem_ex.1 ht with rfl | ht <;> rcases mem_ex.1 c with c | c
        · exact hzA (c ▸ hy)
        · exact c.1 rfl
        · exact nAW hy (c ▸ ht.2)
        · exact nUW (mem_of_mem_erase c.2) ht.2
      · rw [card_erase_of_mem hy, s.cA]; omega
      · rw [card_ex hv hzW', s.cW]
      · rw [card_insert_of_notMem, card_ex, card_erase_of_mem huU, s.cV]
        · omega
        · exact mem_erase.2 ⟨huz.symm, hz⟩
        · exact fun c => nAU hy (mem_of_mem_erase c)
        · rw [mem_ex]
          exact fun c => c.elim (fun e => hvA (e ▸ hy)) fun c => hvU (mem_of_mem_erase c.2)
    have h2 : 1 < (nbr F W y).card := by
      have m : v1 ∈ nbr F W y := mem_nbr.2 ⟨hv, adj⟩
      have h1 := card_pos.2 ⟨v1, m⟩
      by_contra c
      have : (nbr F W y).card = 1 := by omega
      obtain ⟨t, ht⟩ := card_eq_one.1 this
      rw [ht] at m
      exact v_solo y hy (mem_singleton.1 m ▸ ht)
    refine ⟨?_, h2⟩
    rcases hiW y (mem_filter.2 ⟨hy, h2⟩) with e | e
    · exact absurd (e ▸ hy) h2A
    · exact e
  -- 1.15
  have uq : ∀ z ∈ U, ∀ y ∈ A, ∀ y' ∈ A, Solo F U y z → Solo F U y' z → y = y' := by
    intro z hz y hy y' hy' so so'
    by_contra hne
    have hzZ := u_out z hz y hy so
    have huz : u ≠ z := fun e => hzZ (e ▸ hu)
    have hz2 : z ≠ x2 := fun e => h2U (e ▸ hz)
    have zA : ∀ a ∈ A, F.Adj z a → a = y ∨ a = y' := by
      by_cases hn : ∃ t ∈ W, F.Adj z t
      · obtain ⟨t, ht, hzt⟩ := hn
        exact h.two_in_A s hz hzZ hz2 ht hzt hy hy' hne so.mem.2.symm so'.mem.2.symm
      · push Not at hn
        intro a ha c
        have e1 := (u_free z hz y hy so hn).1
        have e2 := (u_free z hz y' hy' so' hn).1
        have m3 : x3 ∈ A ∧ x4 ∈ A := by
          rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
          · exact absurd (e1.trans e2.symm) hne
          · exact ⟨e1 ▸ hy, e2 ▸ hy'⟩
          · exact ⟨e2 ▸ hy', e1 ▸ hy⟩
          · exact absurd (e1.trans e2.symm) hne
        have hl : ¬ Hi x2 x3 x4 z := by
          rintro (e | e | e)
          · exact hz2 e
          · exact nAU m3.1 (e ▸ hz)
          · exact nAU m3.2 (e ▸ hz)
        by_contra hcon
        rw [not_or] at hcon
        exact hcon.2 (h.one (s.sV hz) hzZ hl ⟨s.sA hy, so.mem.2.symm⟩
          ⟨s.sA hy', so'.mem.2.symm⟩ ⟨s.sA ha, c⟩ hne (Ne.symm hcon.1)).symm
    exact h.drop2 s hu huU hz huz hy hy' hne so.only so'.only zA
  -- 1.16
  obtain ⟨two, non⟩ := solo_count s.cA s.cV b.nV uq huU fun y hy so => u_out u huU y hy so hu
  change 2 ≤ BU.card at two
  set N := U.filter fun z => ∀ y ∈ A, ¬ Solo F U y z with hN
  change N.card + 1 ≤ BU.card at non
  have sub : BU ⊆ {x3, x4} := fun y hy => by
    rcases hiU y hy with e | e | e
    · exact absurd (e ▸ (mem_filter.1 hy).1) h2A
    · simp [e]
    · simp [e]
  have eq : BU = {x3, x4} := eq_of_subset_of_card_le sub (by rw [card_pair h.h34]; exact two)
  have c2 : BU.card = 2 := by rw [eq, card_pair h.h34]
  have m3 : x3 ∈ BU := eq ▸ mem_insert_self _ _
  have m4 : x4 ∈ BU := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have x3A := (mem_filter.1 m3).1
  have x4A := (mem_filter.1 m4).1
  have : ∃ z ∈ nbr F U x3, z ∉ N := by
    by_contra c
    push Not at c
    have := card_le_card (show nbr F U x3 ⊆ N from c)
    have := (mem_filter.1 m3).2
    omega
  obtain ⟨z, hz, hzN⟩ := this
  obtain ⟨hzU, h3z⟩ := mem_nbr.1 hz
  have : ∃ y ∈ A, Solo F U y z := by
    by_contra c
    push Not at c
    exact hzN (mem_filter.2 ⟨hzU, c⟩)
  obtain ⟨y, hy, so⟩ := this
  have hzZ := u_out z hzU y hy so
  have hl : ¬ Hi x2 x3 x4 z := by
    rintro (e | e | e)
    · exact h2U (e ▸ hzU)
    · exact nAU x3A (e ▸ hzU)
    · exact nAU x4A (e ▸ hzU)
  have hn : ∃ t ∈ W, F.Adj z t := by
    by_contra c
    push Not at c
    obtain ⟨e, h2⟩ := u_free z hzU y hy so c
    have hyU : 1 < (nbr F U y).card := by
      have : y ∈ BU := by rw [eq]; rcases e with e | e <;> simp [e]
      exact (mem_filter.1 this).2
    have := congrArg card so
    rw [card_singleton] at this
    omega
  obtain ⟨t, ht, hzt⟩ := hn
  have e : y = x3 := h.solo_normal s hzU hzZ hl ht hzt hy x3A so.mem.2.symm h3z.symm
  have := congrArg card so
  rw [e, card_singleton] at this
  have := (mem_filter.1 m3).2
  omega

/-- **Lemma A** and 2.1: if `V` meets `Z` then every vertex outside `V` has a neighbour in `V`,
and none of them is in `Z` -/
theorem Cx.lemmaA (h : Cx F Y Z x2 x3 x4 k) (hk : 3 ≤ k) (s : St F Y k A V W) {v : α}
    (hv : v ∈ Z) (hvV : v ∈ V) :
    (∀ y ∈ A, (nbr F V y).Nonempty) ∧ (∀ y ∈ W, (nbr F V y).Nonempty) ∧
      (∀ y ∈ A, y ∉ Z) ∧ (∀ y ∈ W, y ∉ Z) := by
  have nAV := disjoint_left.1 s.dAV
  have nAW := disjoint_left.1 s.dAW
  have nVW := disjoint_left.1 s.dVW
  have nZA : ∀ y ∈ A, y ∉ Z := fun y hy c => h.notA s c hy
  -- a vertex of `A` with no neighbour in a class meeting `Z`
  have F1 : ∀ P Q : Finset α, St F Y k A P Q → ∀ z ∈ Z, z ∈ P → ∀ a ∈ A, (nbr F P a).Nonempty := by
    intro P Q s z hz hzP a ha
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    have free : ∀ t ∈ P, ¬ F.Adj a t := fun t ht c => by
      have : t ∈ nbr F P a := mem_nbr.2 ⟨ht, c⟩
      rw [hno] at this
      exact notMem_empty _ this
    have nAP := disjoint_left.1 s.dAV
    have hzA : z ∉ A := fun c => nAP c hzP
    refine h.kill hz (P := A.erase a) (Q := ex P z a) (R := Q) (s.iA.sub (erase_subset _ _))
      (ind_ex s.iV fun t ht c => (free t ht c).elim) s.iW ((erase_subset _ _).trans s.sA)
      (sub_ex s.sV (s.sA ha)) s.sW (fun c => hzA (mem_of_mem_erase c)) ?_
      (disjoint_left.1 s.dVW hzP) ?_ (s.dAW.mono_left (erase_subset _ _)) ?_ ?_ ?_ s.cW
    · rw [mem_ex]
      exact fun c => c.elim (fun e => hzA (e ▸ ha)) fun c => c.1 rfl
    · rw [disjoint_left]
      intro t ht c
      obtain ⟨t1, t2⟩ := mem_erase.1 ht
      rcases mem_ex.1 c with c | c
      · exact t1 c
      · exact nAP t2 c.2
    · rw [disjoint_left]
      intro t ht
      rcases mem_ex.1 ht with rfl | ht
      · exact disjoint_left.1 s.dAW ha
      · exact disjoint_left.1 s.dVW ht.2
    · rw [card_erase_of_mem ha, s.cA]; omega
    · rw [card_ex hzP (nAP ha), s.cV]
  have nV := F1 V W s v hv hvV
  -- `W` is not accessible
  have WZ : ∀ w ∈ Z, w ∈ W → False := by
    intro w hw hwW
    have nW := F1 W V s.swap w hw hwW
    exact h.both_meet hk s ⟨nV, nW, nZA⟩ hv hvV hw hwW
  have Wn : ∀ y ∈ W, (nbr F V y).Nonempty := by
    intro w1 hw1
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    have free : ∀ t ∈ V, ¬ F.Adj w1 t := fun t ht c => by
      have : t ∈ nbr F V w1 := mem_nbr.2 ⟨ht, c⟩
      rw [hno] at this
      exact notMem_empty _ this
    have nW : ∀ a ∈ A, (nbr F W a).Nonempty := by
      intro a ha
      by_contra hno'
      rw [not_nonempty_iff_eq_empty] at hno'
      have free' : ∀ t ∈ W, ¬ F.Adj a t := fun t ht c => by
        have : t ∈ nbr F W a := mem_nbr.2 ⟨ht, c⟩
        rw [hno'] at this
        exact notMem_empty _ this
      have hvA : v ∉ A := fun c => nAV c hvV
      have hvW : v ∉ W := nVW hvV
      have hwA : w1 ∉ A := fun c => nAW c hw1
      have hwV : w1 ∉ V := fun c => nVW c hw1
      refine h.kill hv (P := A.erase a) (Q := ex W w1 a) (R := ex V v w1)
        (s.iA.sub (erase_subset _ _)) (ind_ex s.iW fun t ht c => (free' t ht c).elim)
        (ind_ex s.iV fun t ht c => (free t ht c).elim)
        ((erase_subset _ _).trans s.sA) (sub_ex s.sW (s.sA ha)) (sub_ex s.sV (s.sW hw1))
        (fun c => hvA (mem_of_mem_erase c)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [mem_ex]
        exact fun c => c.elim (fun e => hvA (e ▸ ha)) fun c => hvW c.2
      · rw [mem_ex]
        exact fun c => c.elim (fun e => hvW (e ▸ hw1)) fun c => c.1 rfl
      · rw [disjoint_left]
        intro t ht c
        obtain ⟨t1, t2⟩ := mem_erase.1 ht
        rcases mem_ex.1 c with c | c
        · exact t1 c
        · exact nAW t2 c.2
      · rw [disjoint_left]
        intro t ht c
        obtain ⟨t1, t2⟩ := mem_erase.1 ht
        rcases mem_ex.1 c with c | c
        · exact hwA (c ▸ t2)
        · exact nAV t2 c.2
      · rw [disjoint_left]
        intro t ht c
        rcases mem_ex.1 ht with rfl | ht <;> rcases mem_ex.1 c with c | c
        · exact hwA (c ▸ ha)
        · exact nAV ha c.2
        · exact ht.1 c
        · exact nVW c.2 ht.2
      · rw [card_erase_of_mem ha, s.cA]; omega
      · rw [card_ex hw1 (nAW ha), s.cW]
      · rw [card_ex hvV hwV, s.cV]
    exact h.one_meets hk s ⟨nV, nW, nZA⟩ hv hvV hw1 free fun t ht c => WZ t c ht
  exact ⟨nV, Wn, nZA, fun y hy c => WZ y c hy⟩

/-! ### 2.6, removing a triangle -/

theorem Cx.triangle (h : Cx F Y Z x2 x3 x4 k) (hk : 3 ≤ k) (IH : RootedFour α (k - 1))
    (s : St F Y k A V W) (t : Fin 3 → α) (ht : ∀ i, t i ∈ Y) (htZ : ∀ i, t i ∉ Z)
    (hadj : ∀ i j, i ≠ j → F.Adj (t i) (t j)) (K : Finset α) (hK : ∀ v, v ∈ K ↔ ∃ i, t i = v)
    (hout : ∑ i, (nbr F (Y \ K) (t i)).card ≤ 2) : False := by
  have tinj : Function.Injective t := fun i j e => by
    by_contra c
    exact F.irrefl (e ▸ hadj i j c)
  have KY : K ⊆ Y := fun v hv => by
    obtain ⟨i, rfl⟩ := (hK v).1 hv
    exact ht i
  have cK : K.card = 3 := by
    have : K = univ.image t := ext fun v => by simp [hK]
    rw [this, card_image_of_injective _ tinj, card_univ, Fintype.card_fin]
  -- each class meets `K` exactly once
  have inter : ∀ S : Finset α, Ind F S → (S ∩ K).card ≤ 1 := by
    intro S iS
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha1, ha2⟩ := mem_inter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_inter.1 hb
    obtain ⟨i, rfl⟩ := (hK a).1 ha2
    obtain ⟨j, rfl⟩ := (hK b).1 hb2
    by_contra c
    exact iS _ ha1 _ hb1 (hadj i j fun e => c (e ▸ rfl))
  have cover := s.cover h.cY
  have one : (A ∩ K).card = 1 ∧ (V ∩ K).card = 1 ∧ (W ∩ K).card = 1 := by
    have e : (A ∩ K) ∪ (V ∩ K) ∪ (W ∩ K) = K := by
      rw [← union_inter_distrib_right, ← union_inter_distrib_right, cover, inter_eq_right.2 KY]
    have c := congrArg card e
    rw [card_union_of_disjoint, card_union_of_disjoint, cK] at c
    · have := inter A s.iA
      have := inter V s.iV
      have := inter W s.iW
      omega
    · exact s.dAV.mono inter_subset_left inter_subset_left
    · exact disjoint_union_left.2 ⟨s.dAW.mono inter_subset_left inter_subset_left,
        s.dVW.mono inter_subset_left inter_subset_left⟩
  have cd : ∀ S : Finset α, (S ∩ K).card = 1 → (S \ K).card = S.card - 1 := fun S e => by
    have := card_sdiff_add_card_inter S K
    omega
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = Y \ K := ⟨_, rfl⟩
  have memY : ∀ v, v ∈ Y' ↔ v ∈ Y ∧ v ∉ K := fun v => by rw [hY', mem_sdiff]
  have sub : ∀ S : Finset α, S ⊆ Y → S \ K ⊆ Y' := fun S hS v hv => by
    exact (memY _).2 ⟨hS (mem_sdiff.1 hv).1, (mem_sdiff.1 hv).2⟩
  have ZY' : Z ⊆ Y' := fun z hz => by
    refine (memY _).2 ⟨h.hZ hz, fun c => ?_⟩
    obtain ⟨i, rfl⟩ := (hK z).1 c
    exact htZ i hz
  -- the smaller instance
  obtain ⟨d, hd⟩ : ∃ d : α → ℕ, Over F Y' 3 (k - 1) 0 d := by
    refine ⟨fun v => if v ∈ A then 0 else if v ∈ V then 1 else 2, ?_, ?_, by omega, ?_⟩
    · intro v _
      split_ifs <;> omega
    · intro a ha b hb hab
      have mem : ∀ v ∈ Y', v ∈ A ∨ v ∈ V ∨ v ∈ W := fun v hv => by
        have : v ∈ A ∪ V ∪ W := cover ▸ ((memY _).1 hv).1
        simpa [or_assoc] using this
      dsimp only
      intro e
      rcases mem a ha with a1 | a1 | a1 <;> rcases mem b hb with b1 | b1 | b1
      all_goals
        first
          | exact s.iA _ a1 _ b1 hab
          | exact s.iV _ a1 _ b1 hab
          | exact s.iW _ a1 _ b1 hab
          | (have na : ∀ v ∈ V, v ∉ A := fun v hv c => disjoint_left.1 s.dAV c hv
             have nb' : ∀ v ∈ W, v ∉ A := fun v hv c => disjoint_left.1 s.dAW c hv
             have nc : ∀ v ∈ W, v ∉ V := fun v hv c => disjoint_left.1 s.dVW c hv
             revert e
             simp [a1, b1, na, nb', nc])
    · intro i hi
      have mem : ∀ v ∈ Y', v ∈ A ∨ v ∈ V ∨ v ∈ W := fun v hv => by
        have : v ∈ A ∪ V ∪ W := cover ▸ ((memY _).1 hv).1
        simpa [or_assoc] using this
      have na : ∀ v ∈ V, v ∉ A := fun v hv c => disjoint_left.1 s.dAV c hv
      have nb' : ∀ v ∈ W, v ∉ A := fun v hv c => disjoint_left.1 s.dAW c hv
      have nc : ∀ v ∈ W, v ∉ V := fun v hv c => disjoint_left.1 s.dVW c hv
      have c0 : cls Y' (fun v => if v ∈ A then 0 else if v ∈ V then 1 else 2) 0 = A \ K := by
        ext v
        rw [mem_cls, memY, mem_sdiff]
        constructor
        · rintro ⟨⟨-, v2⟩, e⟩
          refine ⟨?_, v2⟩
          by_contra c
          rw [if_neg c] at e
          split_ifs at e <;> omega
        · rintro ⟨v1, v2⟩
          exact ⟨⟨s.sA v1, v2⟩, if_pos v1⟩
      have c1 : cls Y' (fun v => if v ∈ A then 0 else if v ∈ V then 1 else 2) 1 = V \ K := by
        ext v
        rw [mem_cls, memY, mem_sdiff]
        constructor
        · rintro ⟨⟨-, v2⟩, e⟩
          refine ⟨?_, v2⟩
          by_contra c
          rw [if_neg c] at e
          split_ifs at e <;> omega
        · rintro ⟨v1, v2⟩
          exact ⟨⟨s.sV v1, v2⟩, by rw [if_neg (na v v1), if_pos v1]⟩
      have c2 : cls Y' (fun v => if v ∈ A then 0 else if v ∈ V then 1 else 2) 2 = W \ K := by
        ext v
        rw [mem_cls, mem_sdiff]
        constructor
        · rintro ⟨v0, e⟩
          refine ⟨?_, ((memY _).1 v0).2⟩
          rcases mem v v0 with a | a | a
          · rw [if_pos a] at e; omega
          · rw [if_neg (na v a), if_pos a] at e; omega
          · exact a
        · rintro ⟨v1, v2⟩
          exact ⟨(memY _).2 ⟨s.sW v1, v2⟩, by rw [if_neg (nb' v v1), if_neg (nc v v1)]⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [c0, cd A one.1, s.cA, if_pos rfl]; omega
      · rw [c1, cd V one.2.1, s.cV, if_neg (by omega)]; omega
      · rw [c2, cd W one.2.2, s.cW, if_neg (by omega)]; omega
  obtain ⟨z, hz, d', hd'⟩ := IH F Y' Z x2 x3 x4 h.h23 h.h24 h.h34 ZY' h.hZne
    (fun v hv => le_trans (Nat.add_le_add_right
      (card_le_card (filter_subset_filter _ fun x hx => ((memY x).1 hx).1)) _)
      (h.hdeg v ((memY _).1 hv).1))
    ⟨d, 0, hd⟩
  -- put the triangle back
  set C : Fin 3 → Finset α := fun i => cls (Y'.erase z) d' i.val with hC
  set E := univ.filter fun p : Fin 3 × Fin 3 => ∃ v ∈ C p.2, F.Adj (t p.1) v with hE
  have Csub : ∀ i, C i ⊆ Y' := fun i => (filter_subset _ _).trans (erase_subset _ _)
  have Cd : ∀ i j, i ≠ j → Disjoint (C i) (C j) := fun i j hij => by
    rw [disjoint_left]
    intro v h1 h2
    exact hij (Fin.ext ((mem_cls.1 h1).2.symm.trans (mem_cls.1 h2).2))
  have cE : E.card ≤ 2 := by
    have ex1 : ∀ p ∈ E, ∃ v ∈ C p.2, F.Adj (t p.1) v := fun p hp => (mem_filter.1 hp).2
    rcases E.eq_empty_or_nonempty with e | ⟨p0, _⟩
    · simp [e]
    haveI : Nonempty α := ⟨t 0⟩
    rw [← hY'] at hout
    choose! f hf using ex1
    refine le_trans ?_ (le_trans (le_of_eq (card_sigma univ fun i => nbr F Y' (t i))) hout)
    refine card_le_card_of_injOn (fun p => (⟨p.1, f p⟩ : Σ _ : Fin 3, α)) (fun p hp => ?_)
      (fun p hp q hq e => ?_)
    · exact mem_sigma.2 ⟨mem_univ _, mem_nbr.2 ⟨Csub _ (hf p hp).1, (hf p hp).2⟩⟩
    · obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 e
      have e2 := eq_of_heq e2
      refine Prod.ext e1 ?_
      by_contra c
      exact disjoint_left.1 (Cd _ _ c) (hf p hp).1 (e2 ▸ (hf q hq).1)
  obtain ⟨σ, hσ⟩ := perm_avoid E cE
  have free : ∀ i, ∀ v ∈ C (σ i), ¬ F.Adj (t i) v := fun i v hv c =>
    hσ i (mem_filter.2 ⟨mem_univ _, v, hv, c⟩)
  have tK : ∀ i, t i ∈ K := fun i => (hK _).2 ⟨i, rfl⟩
  have tC : ∀ i j, t i ∉ C j := fun i j c => ((memY _).1 (Csub j c)).2 (tK i)
  set D : Fin 3 → Finset α := fun i => insert (t i) (C (σ i)) with hD
  have iD : ∀ i, Ind F (D i) := fun i =>
    Ind.ins (fun a ha b hb c => hd'.2.1 a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 c
      ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)) (free i)
  have cD : ∀ i, (D i).card = k := fun i => by
    have c : (C (σ i)).card = k - 1 := hd'.2.2 _ (σ i).isLt
    change (insert (t i) (C (σ i))).card = k
    rw [card_insert_of_notMem (tC _ _), c]
    omega
  have zY' : z ∈ Y' := h.hZ hz |> fun _ => ZY' hz
  have sD : ∀ i, D i ⊆ Y.erase z := fun i v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · exact mem_erase.2 ⟨fun e => ((memY _).1 zY').2 (e ▸ tK i), ht i⟩
    · obtain ⟨v1, v2⟩ := mem_erase.1 (mem_cls.1 hv).1
      exact mem_erase.2 ⟨v1, ((memY _).1 v2).1⟩
  have dD : ∀ i j, i ≠ j → Disjoint (D i) (D j) := fun i j hij => by
    rw [disjoint_left]
    intro v h1 h2
    rcases mem_insert.1 h1 with e1 | h1 <;> rcases mem_insert.1 h2 with e2 | h2
    · exact hij (tinj (e1.symm.trans e2))
    · exact tC i _ (e1 ▸ h2)
    · exact tC j _ (e2 ▸ h1)
    · exact disjoint_left.1 (Cd _ _ fun e => hij (σ.injective e)) h1 h2
  exact h.no z hz ⟨D 0, D 1, D 2, iD 0, iD 1, iD 2, sD 0, sD 1, sD 2, dD 0 1 (by decide),
    dD 0 2 (by decide), dD 1 2 (by decide), cD 0, cD 1, cD 2⟩

/-- 2.6 for three named vertices, each with its neighbours outside the triangle -/
theorem Cx.tri (h : Cx F Y Z x2 x3 x4 k) (hk : 3 ≤ k) (IH : RootedFour α (k - 1))
    (s : St F Y k A V W) {a b c : α} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (haZ : a ∉ Z)
    (hbZ : b ∉ Z) (hcZ : c ∉ Z) (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
    (na nb' nc : Finset α) (hna : ∀ v ∈ Y, F.Adj a v → v ≠ b → v ≠ c → v ∈ na)
    (hnb : ∀ v ∈ Y, F.Adj b v → v ≠ a → v ≠ c → v ∈ nb')
    (hnc : ∀ v ∈ Y, F.Adj c v → v ≠ a → v ≠ b → v ∈ nc)
    (hsum : na.card + nb'.card + nc.card ≤ 2) : False := by
  obtain ⟨t, t0, t1, t2⟩ : ∃ t : Fin 3 → α, t 0 = a ∧ t 1 = b ∧ t 2 = c :=
    ⟨fun i => if i = 0 then a else if i = 1 then b else c, rfl, rfl, rfl⟩
  have memK : ∀ v, v ∈ ({a, b, c} : Finset α) ↔ ∃ i, t i = v := fun v => by
    simp only [mem_insert, mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, t0, t1, t2, eq_comm]
  have bound : ∀ (x : α) (n : Finset α), (∀ v ∈ Y, F.Adj x v → v ≠ a → v ≠ b → v ≠ c → v ∈ n) →
      (nbr F (Y \ {a, b, c}) x).card ≤ n.card := by
    intro x n hn
    refine card_le_card fun v hv => ?_
    obtain ⟨v1, v2⟩ := mem_nbr.1 hv
    obtain ⟨v3, v4⟩ := mem_sdiff.1 v1
    simp only [mem_insert, mem_singleton, not_or] at v4
    exact hn v v3 v2 v4.1 v4.2.1 v4.2.2
  refine h.triangle hk IH s t (fun i => ?_) (fun i => ?_) (fun i j hij => ?_) {a, b, c} memK ?_
  · fin_cases i <;> simpa only [t0, t1, t2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · fin_cases i <;> simpa only [t0, t1, t2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · fin_cases i <;> fin_cases j <;>
      simp only [t0, t1, t2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
        | exact absurd rfl hij
        | exact ab
        | exact ac
        | exact bc
        | exact ab.symm
        | exact ac.symm
        | exact bc.symm
  · rw [Fin.sum_univ_three, t0, t1, t2]
    have h1 := bound a na fun v hv c1 _ c2 c3 => hna v hv c1 c2 c3
    have h2 := bound b nb' fun v hv c1 c2 _ c3 => hnb v hv c1 c2 c3
    have h3 := bound c nc fun v hv c1 c2 c3 _ => hnc v hv c1 c2 c3
    omega

/-! ### sections 3 to 5 -/

/-- the weight of the class that meets `Z` -/
noncomputable def wt4 (x2 x3 x4 : α) (V : Finset α) : ℕ :=
  (if x2 ∈ V then 2 else 0) + (if x3 ∈ V then 1 else 0) + (if x4 ∈ V then 1 else 0)

theorem wt4_ex {V : Finset α} {z g : α} (hg : g ∉ V) (hz : z ∈ V) :
    wt4 x2 x3 x4 (ex V z g) + wt4 x2 x3 x4 ({z} : Finset α)
      = wt4 x2 x3 x4 V + wt4 x2 x3 x4 ({g} : Finset α) := by
  have key : ∀ t : α, (if t ∈ ex V z g then 1 else 0) + (if t ∈ ({z} : Finset α) then 1 else 0)
      = (if t ∈ V then 1 else 0) + (if t ∈ ({g} : Finset α) then 1 else (0 : ℕ)) := by
    intro t
    simp only [mem_ex, mem_singleton]
    have gz : g ≠ z := fun e => hg (e ▸ hz)
    by_cases h1 : t = z
    · subst h1
      simp [gz.symm, hz]
    by_cases h2 : t = g
    · subst h2
      simp [h1, hg]
    simp [h1, h2]
  have k2 := key x2
  have k3 := key x3
  have k4 := key x4
  unfold wt4
  have d : ∀ (p : Prop) [Decidable p], (if p then 2 else 0) = 2 * (if p then 1 else (0 : ℕ)) :=
    fun p _ => by split_ifs <;> rfl
  rw [d (x2 ∈ ex V z g), d (x2 ∈ ({z} : Finset α)), d (x2 ∈ V), d (x2 ∈ ({g} : Finset α))]
  omega

/-! ### identities between exchanged classes -/

theorem un_insert {P Q : Finset α} {c z : α} (hc : c ∈ P) :
    insert c Q ∪ ex P c z = insert z (P ∪ Q) := by
  ext t
  simp only [mem_union, mem_insert, mem_ex]
  have : t = c → t ∈ P := fun e => e ▸ hc
  tauto

theorem un_erase {P Q : Finset α} {q z : α} (hq : q ∈ P) (hqQ : q ∉ Q) (hqz : q ≠ z) :
    ex P q z ∪ Q = (insert z (P ∪ Q)).erase q := by
  ext t
  rw [mem_erase, mem_insert, mem_union, mem_union, mem_ex]
  have h1 : t = z → t ≠ q := fun e c => hqz (c.symm.trans e)
  have h2 : t ∈ Q → t ≠ q := fun c e => hqQ (e ▸ c)
  have : t = q → t ∈ P := fun e => e ▸ hq
  tauto

theorem un_cycle {P Q : Finset α} {c c1 z : α} (hc : c ∈ P) (hc1 : c1 ∈ Q) :
    insert c1 (ex P c z) ∪ ex Q c1 c = insert z (P ∪ Q) := by
  ext t
  simp only [mem_union, mem_insert, mem_ex]
  have h2 : t = c → t ∈ P := fun d => d ▸ hc
  have h3 : t = c1 → t ∈ Q := fun d => d ▸ hc1
  tauto

theorem un_cycle' {P Q : Finset α} {c c1 z : α} (hc : c ∈ P) (hzc : z ≠ c1) (hcc : c ≠ c1)
    (hP : c1 ∉ P) : ex P c z ∪ ex Q c1 c = (insert z (P ∪ Q)).erase c1 := by
  ext t
  rw [mem_erase, mem_insert, mem_union, mem_union, mem_ex, mem_ex]
  have h1 : t = z → t ≠ c1 := fun d e => hzc (d.symm.trans e)
  have h2 : t = c → t ∈ P := fun d => d ▸ hc
  have h3 : t = c → t ≠ c1 := fun d e => hcc (d.symm.trans e)
  have h4 : t ∈ P → t ≠ c1 := fun d e => hP (e ▸ d)
  tauto

/-- the excess over three allowed to the three special vertices adds up to at most four -/
theorem excess_le {V B : Finset α} {x2 x3 x4 : α} (h : ∀ v ∈ V, v ∉ B) :
    ∑ z ∈ V, ((if z = x2 then 2 + (if x3 ∈ B then 1 else 0) + (if x4 ∈ B then 1 else 0) else 0)
      + (if z = x3 then 1 + (if x2 ∈ B ∧ x4 ∈ B then 1 else 0) else 0)
      + (if z = x4 then 1 + (if x2 ∈ B ∧ x3 ∈ B then 1 else 0) else 0)) ≤ 4 := by
  simp only [sum_add_distrib, sum_ite_eq']
  have e2 := h x2
  have e3 := h x3
  have e4 := h x4
  by_cases a2 : x2 ∈ V <;> by_cases a3 : x3 ∈ V <;> by_cases a4 : x4 ∈ V <;>
    by_cases b2 : x2 ∈ B <;> by_cases b3 : x3 ∈ B <;> by_cases b4 : x4 ∈ B <;>
    simp_all

set_option maxHeartbeats 1000000 in
theorem Cx.final (h : Cx F Y Z x2 x3 x4 k) (hk : 3 ≤ k) (IH : RootedFour α (k - 1))
    (s : St F Y k A V W) (hVZ : (V ∩ Z).Nonempty)
    (best : ∀ A' V' W', St F Y k A' V' W' → (V' ∩ Z).Nonempty →
      wt4 x2 x3 x4 V' ≤ wt4 x2 x3 x4 V) : False := by
  obtain ⟨v0, hv0⟩ := hVZ
  obtain ⟨v0V, v0Z⟩ := mem_inter.1 hv0
  obtain ⟨nA, nW, ZA, ZW⟩ := h.lemmaA hk s v0Z v0V
  set B := A ∪ W with hB
  have nAV := disjoint_left.1 s.dAV
  have nAW := disjoint_left.1 s.dAW
  have nVW := disjoint_left.1 s.dVW
  have BV : ∀ y ∈ B, y ∉ V := fun y hy c => (mem_union.1 hy).elim (fun a => nAV a c) (nVW c)
  have BY : B ⊆ Y := union_subset s.sA s.sW
  have BZ : ∀ y ∈ B, y ∉ Z := fun y hy => (mem_union.1 hy).elim (ZA y) (ZW y)
  have BnV : ∀ y ∈ B, (nbr F V y).Nonempty := fun y hy => (mem_union.1 hy).elim (nA y) (nW y)
  have cB : B.card = 2 * k + 1 := by rw [hB, card_union_of_disjoint s.dAW, s.cA, s.cW]; omega
  have cover := s.cover h.cY
  have inVB : ∀ t ∈ Y, t ∈ V ∨ t ∈ B := fun t ht => by
    rw [← cover] at ht
    simp only [mem_union] at ht
    rcases ht with (c | c) | c
    exacts [.inr (mem_union_left _ c), .inl c, .inr (mem_union_right _ c)]
  -- 2.2
  have eB : ∀ y ∈ B, ∀ S : Finset α, (∀ u ∈ S, u ∈ B ∧ F.Adj y u) →
      S.card + 2 ≤ bd4 x2 x3 x4 y := by
    intro y hy S hS
    obtain ⟨t, ht⟩ := BnV y hy
    obtain ⟨tV, yt⟩ := mem_nbr.1 ht
    have := h.le (BY hy) (S := insert t S) (by
      intro u hu
      rcases mem_insert.1 hu with rfl | hu
      exacts [⟨s.sV tV, yt⟩, ⟨BY (hS u hu).1, (hS u hu).2⟩])
    rw [if_neg (BZ y hy), card_insert_of_notMem fun c => BV t (hS t c).1 tV] at this
    omega
  -- `V` with `g` in place of `z`
  have exV : ∀ z g : α, z ∈ V → g ∈ B → Solo F V g z → z ∉ Z →
      Ind F (ex V z g) ∧ ex V z g ⊆ Y ∧ (ex V z g).card = k ∧ (ex V z g ∩ Z).Nonempty := by
    intro z g hz hg so hzZ
    refine ⟨ind_ex s.iV so.only, sub_ex s.sV (BY hg), by rw [card_ex hz (BV g hg), s.cV],
      v0, mem_inter.2 ⟨mem_ex.2 (.inr ⟨fun e => hzZ (e ▸ v0Z), v0V⟩), v0Z⟩⟩
  -- a state made of the new `V` and a partition of what is left
  have mk : ∀ z g : α, z ∈ V → g ∈ B → Solo F V g z → z ∉ Z → ∀ P Q : Finset α,
      Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = insert z (B.erase g) → P.card = k + 1 →
      Q.card = k → St F Y k P (ex V z g) Q := by
    intro z g hz hg so hzZ P Q iP iQ dPQ un cP cQ
    obtain ⟨i1, s1, c1, -⟩ := exV z g hz hg so hzZ
    have zB : z ∉ B := fun c => BV z c hz
    have sub : ∀ S : Finset α, S ⊆ P ∪ Q → S ⊆ Y ∧ Disjoint S (ex V z g) := by
      intro S hS
      refine ⟨fun t ht => ?_, disjoint_left.2 fun t ht c => ?_⟩
      · have := hS ht
        rw [un, mem_insert] at this
        rcases this with rfl | this
        exacts [s.sV hz, BY (mem_of_mem_erase this)]
      · have := hS ht
        rw [un, mem_insert] at this
        rcases mem_ex.1 c with c | ⟨c1, c2⟩ <;> rcases this with e | e
        · exact zB ((c.symm.trans e) ▸ hg)
        · exact (mem_erase.1 e).1 c
        · exact c1 e
        · exact BV t (mem_of_mem_erase e) c2
    have sP := sub P subset_union_left
    have sQ := sub Q subset_union_right
    exact ⟨iP, i1, iQ, sP.1, s1, sQ.1, sP.2, dPQ, sQ.2.symm, cP, c1, cQ⟩
  -- the new `V` cannot be heavier
  have heavier : ∀ z g : α, z ∈ V → g ∈ B → Solo F V g z → z ∉ Z → ∀ P Q : Finset α,
      Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = insert z (B.erase g) → P.card = k + 1 →
      Q.card = k → wt4 x2 x3 x4 V < wt4 x2 x3 x4 (ex V z g) → False := by
    intro z g hz hg so hzZ P Q iP iQ dPQ un cP cQ lt
    have := best _ _ _ (mk z g hz hg so hzZ P Q iP iQ dPQ un cP cQ) (exV z g hz hg so hzZ).2.2.2
    omega
  -- 3.1: every graph `B - g` of maximum degree two splits
  have good : ∀ g ∈ B, (∀ v ∈ B, v ≠ g → (B.filter (F.Adj v)).card ≤ 2) →
      ∃ P Q, Ind F P ∧ Ind F Q ∧ Disjoint P Q ∧ P ∪ Q = B.erase g ∧ P.card = k ∧ Q.card = k := by
    intro g hg hdeg
    refine balance (B := B.erase g) (k := k) (by rw [card_erase_of_mem hg, cB]; omega)
      (fun v hv => ?_) (A.erase g) (W.erase g) (s.iA.sub (erase_subset _ _))
      (s.iW.sub (erase_subset _ _)) (s.dAW.mono (erase_subset _ _) (erase_subset _ _)) ?_
    · exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
        (hdeg v (mem_of_mem_erase hv) (mem_erase.1 hv).1)
    · rw [hB, erase_union_distrib]
  have deg3 : ∀ v ∈ B, (B.filter (F.Adj v)).card ≤ 3 := by
    intro v hv
    have := eB v hv (B.filter (F.Adj v)) fun u hu => ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
    have := bd4_le5 (x2 := x2) (x3 := x3) (x4 := x4) v
    omega
  have deg2 : ∀ v ∈ B, v ≠ x2 → (B.filter (F.Adj v)).card ≤ 2 := by
    intro v hv hv2
    have := eB v hv (B.filter (F.Adj v)) fun u hu => ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
    have := bd4_le4 (x3 := x3) (x4 := x4) hv2
    omega
  have low1 : ∀ v ∈ B, ¬ Hi x2 x3 x4 v → ∀ S : Finset α, (∀ u ∈ S, u ∈ B ∧ F.Adj v u) →
      S.card ≤ 1 := by
    intro v hv hl S hS
    have := eB v hv S hS
    rw [bd4_low hl] at this
    omega
  -- 3.2
  have zout : ∀ z g : α, g ∈ B → Solo F V g z → ∀ P Q : Finset α, Ind F P → Ind F Q →
      Disjoint P Q → P ∪ Q = B.erase g → P.card = k → Q.card = k → z ∉ Z := by
    intro z g hg so P Q iP iQ dPQ un cP cQ hzZ
    have hz := so.mem.1
    have sub : ∀ S : Finset α, S ⊆ P ∪ Q → S ⊆ Y ∧ z ∉ S ∧ Disjoint (ex V z g) S := by
      intro S hS
      have mem : ∀ t ∈ S, t ∈ B ∧ t ≠ g := fun t ht => by
        have := hS ht
        rw [un] at this
        exact ⟨mem_of_mem_erase this, (mem_erase.1 this).1⟩
      refine ⟨fun t ht => BY (mem t ht).1, fun c => BV z (mem z c).1 hz,
        disjoint_left.2 fun t c ht => ?_⟩
      rcases mem_ex.1 c with c | c
      · exact (mem t ht).2 c
      · exact BV t (mem t ht).1 c.2
    have sP := sub P subset_union_left
    have sQ := sub Q subset_union_right
    refine h.kill hzZ (ind_ex s.iV so.only) iP iQ (sub_ex s.sV (BY hg)) sP.1 sQ.1 ?_ sP.2.1
      sQ.2.1 sP.2.2 sQ.2.2 dPQ (by rw [card_ex hz (BV g hg), s.cV]) cP cQ
    rw [mem_ex]
    exact fun c => c.elim (fun e => BV z (e ▸ hg) hz) fun c => c.1 rfl
  -- splitting a set of two independent parts after adding `z`
  have addz : ∀ z g : α, z ∈ V → g ∈ B → ∀ P Q : Finset α, Ind F P → Disjoint P Q →
      P ∪ Q = B.erase g → P.card = k → (∀ t ∈ P, ¬ F.Adj z t) →
      Ind F (insert z P) ∧ Disjoint (insert z P) Q ∧ insert z P ∪ Q = insert z (B.erase g) ∧
        (insert z P).card = k + 1 := by
    intro z g hz hg P Q iP dPQ un cP free
    have zB : z ∉ B := fun c => BV z c hz
    have zP : z ∉ P := fun c => zB (mem_of_mem_erase (un ▸ mem_union_left _ c))
    have zQ : z ∉ Q := fun c => zB (mem_of_mem_erase (un ▸ mem_union_right _ c))
    exact ⟨iP.ins free, disjoint_insert_left.2 ⟨zQ, dPQ⟩, by rw [insert_union, un],
      by rw [card_insert_of_notMem zP, cP]⟩
  have wz : ∀ z g : α, z ∈ V → g ∈ B →
      wt4 x2 x3 x4 (ex V z g) + wt4 x2 x3 x4 ({z} : Finset α)
        = wt4 x2 x3 x4 V + wt4 x2 x3 x4 ({g} : Finset α) :=
    fun z g hz hg => wt4_ex (BV g hg) hz
  have wt_one : ∀ z : α, z ≠ x2 → wt4 x2 x3 x4 ({z} : Finset α) ≤ 1 := by
    intro z hz
    unfold wt4
    rw [if_neg (by simpa using hz.symm)]
    simp only [mem_singleton]
    have : ¬ (x3 = z ∧ x4 = z) := fun c => h.h34 (c.1.trans c.2.symm)
    split_ifs <;> simp_all
  have wt_two : wt4 x2 x3 x4 ({x2} : Finset α) = 2 := by
    unfold wt4
    simp [h.h23.symm, h.h24.symm]
  have wt_low : ∀ z : α, ¬ Hi x2 x3 x4 z → wt4 x2 x3 x4 ({z} : Finset α) = 0 := by
    intro z hz
    unfold Hi at hz
    rw [not_or, not_or] at hz
    unfold wt4
    simp [Ne.symm hz.1, Ne.symm hz.2.1, Ne.symm hz.2.2]
  have wt_34 : ∀ z : α, z = x3 ∨ z = x4 → wt4 x2 x3 x4 ({z} : Finset α) = 1 := by
    intro z hz
    unfold wt4
    rcases hz with rfl | rfl
    · simp [h.h23, h.h34.symm]
    · simp [h.h24, h.h34]
  -- 2.5: the new `V` together with one more vertex
  have big : ∀ z g : α, z ∈ V → g ∈ B → Solo F V g z → z ∉ Z → ∀ q ∈ B.erase g,
      (∀ t ∈ ex V z g, ¬ F.Adj q t) → ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q →
      P ∪ Q = (insert z (B.erase g)).erase q → P.card = k → Q.card = k → False := by
    intro z g hz hg so hzZ q hq free P Q iP iQ dPQ un cP cQ
    obtain ⟨i1, s1, c1, -⟩ := exV z g hz hg so hzZ
    have zB : z ∉ B := fun c => BV z c hz
    have qB : q ∈ B := mem_of_mem_erase hq
    have qV : q ∉ ex V z g := fun c =>
      (mem_ex.1 c).elim (mem_erase.1 hq).1 fun c => BV q qB c.2
    have sub : ∀ S : Finset α, S ⊆ P ∪ Q → S ⊆ Y ∧ Disjoint (insert q (ex V z g)) S := by
      intro S hS
      have mem : ∀ t ∈ S, t ≠ q ∧ (t = z ∨ t ∈ B.erase g) := fun t ht => by
        have := hS ht
        rw [un, mem_erase, mem_insert] at this
        exact this
      refine ⟨fun t ht => ?_, disjoint_left.2 fun t c ht => ?_⟩
      · rcases (mem t ht).2 with e | e
        exacts [e ▸ s.sV hz, BY (mem_of_mem_erase e)]
      · obtain ⟨m1, m2⟩ := mem t ht
        rcases mem_insert.1 c with c | c
        · exact m1 c
        rcases mem_ex.1 c with c | ⟨d1, d2⟩ <;> rcases m2 with e | e
        · exact zB ((c.symm.trans e) ▸ hg)
        · exact (mem_erase.1 e).1 c
        · exact d1 e
        · exact BV t (mem_of_mem_erase e) d2
    have sP := sub P subset_union_left
    have sQ := sub Q subset_union_right
    have st : St F Y k (insert q (ex V z g)) P Q :=
      ⟨i1.ins free, iP, iQ, insert_subset (BY qB) s1, sP.1, sQ.1, sP.2, sQ.2, dPQ,
        by rw [card_insert_of_notMem qV, c1], cP, cQ⟩
    exact h.notA st v0Z (mem_insert_of_mem (mem_ex.2 (.inr ⟨fun e => hzZ (e ▸ v0Z), v0V⟩)))
  -- exchange `z` for the only neighbour `q` it has in a class
  have swapq : ∀ z g : α, z ∈ V → g ∈ B → Solo F V g z → z ∉ Z → ∀ P Q : Finset α,
      Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = B.erase g → P.card = k → Q.card = k →
      ∀ q ∈ P, (∀ t ∈ P, F.Adj z t → t = q) → (∀ t ∈ ex V z g, ¬ F.Adj q t) → False := by
    intro z g hz hg so hzZ P Q iP iQ dPQ un cP cQ q hq only free
    have zB : z ∉ B := fun c => BV z c hz
    have zP : z ∉ P := fun c => zB (mem_of_mem_erase (un ▸ mem_union_left _ c))
    have zQ : z ∉ Q := fun c => zB (mem_of_mem_erase (un ▸ mem_union_right _ c))
    have qg : q ∈ B.erase g := un ▸ mem_union_left _ hq
    have qz : q ≠ z := fun e => zP (e ▸ hq)
    have qQ : q ∉ Q := disjoint_left.1 dPQ hq
    refine big z g hz hg so hzZ q qg free (ex P q z) Q (ind_ex iP only) iQ ?_ ?_
      (by rw [card_ex hq zP, cP]) cQ
    · rw [disjoint_left]
      intro t ht
      rcases mem_ex.1 ht with rfl | ht
      exacts [zQ, disjoint_left.1 dPQ ht.2]
    · rw [← un]
      exact un_erase hq qQ qz
  -- 3.3
  have x2two : x2 ∈ B → 1 < (nbr F V x2).card := by
    intro h2
    by_contra hc
    have h1 : (nbr F V x2).card = 1 := by
      have := card_pos.2 (BnV x2 h2)
      omega
    obtain ⟨z, so⟩ := card_eq_one.1 h1
    have so : Solo F V x2 z := so
    have hz := so.mem.1
    have hz2 : z ≠ x2 := fun e => BV x2 h2 (e ▸ hz)
    obtain ⟨P, Q, iP, iQ, dPQ, un, cP, cQ⟩ := good x2 h2 (fun v hv hv2 => deg2 v hv hv2)
    have hzZ := zout z x2 h2 so P Q iP iQ dPQ un cP cQ
    have lt : wt4 x2 x3 x4 V < wt4 x2 x3 x4 (ex V z x2) := by
      have e := wz z x2 hz h2
      have := wt_one z hz2
      rw [wt_two] at e
      omega
    -- `z` has a neighbour in both parts
    have both : ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = B.erase x2 →
        P.card = k → Q.card = k → ∃ t ∈ P, F.Adj z t := by
      intro P Q iP iQ dPQ un cP cQ
      by_contra hno
      push Not at hno
      obtain ⟨i1, d1, u1, c1⟩ := addz z x2 hz h2 P Q iP dPQ un cP hno
      exact heavier z x2 hz h2 so hzZ _ _ i1 iQ d1 u1 c1 cQ lt
    obtain ⟨c, hcP, zc⟩ := both P Q iP iQ dPQ un cP cQ
    obtain ⟨c', hcQ, zc'⟩ := both Q P iQ iP dPQ.symm (by rwa [union_comm]) cQ cP
    have cB' : c ∈ B := mem_of_mem_erase (un ▸ mem_union_left _ hcP)
    have c'B : c' ∈ B := mem_of_mem_erase (un ▸ mem_union_right _ hcQ)
    have c2 : c ≠ x2 := (mem_erase.1 (un ▸ mem_union_left _ hcP : c ∈ B.erase x2)).1
    have c'2 : c' ≠ x2 := (mem_erase.1 (un ▸ mem_union_right _ hcQ : c' ∈ B.erase x2)).1
    have cc' : c ≠ c' := fun e => disjoint_left.1 dPQ hcP (e ▸ hcQ)
    have zx2 : F.Adj z x2 := so.mem.2.symm
    have c_out : ∀ t ∈ B, F.Adj z t → t ∉ V := fun t ht _ => BV t ht
    have four : ∀ t, t ∈ Y → F.Adj z t → t = x2 ∨ t = c ∨ t = c' := by
      intro t ht zt
      by_contra hcon
      rw [not_or, not_or] at hcon
      have := h.le (s.sV hz) (S := {t, x2, c, c'}) (by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        exacts [⟨ht, zt⟩, ⟨BY h2, zx2⟩, ⟨BY cB', zc⟩, ⟨BY c'B, zc'⟩])
      rw [if_neg hzZ, card_insert_of_notMem (by simp [hcon.1, hcon.2.1, hcon.2.2]),
        card_insert_of_notMem (by simp [c2.symm, c'2.symm]), card_pair cc'] at this
      have := bd4_le4 (x3 := x3) (x4 := x4) hz2
      omega
    have z34 : z = x3 ∨ z = x4 := by
      by_contra c34
      have hl : ¬ Hi x2 x3 x4 z := by
        rintro (e | e)
        exacts [hz2 e, c34 e]
      have := h.one (s.sV hz) hzZ hl ⟨BY h2, zx2⟩ ⟨BY cB', zc⟩ ⟨BY c'B, zc'⟩ c2.symm c'2.symm
      exact cc' this
    -- one of the two neighbours is normal
    have fin : ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = B.erase x2 →
        P.card = k → Q.card = k → ∀ c ∈ P, ∀ c' ∈ Q, F.Adj z c → F.Adj z c' →
        (∀ t ∈ Y, F.Adj z t → t = x2 ∨ t = c ∨ t = c') → ¬ Hi x2 x3 x4 c → False := by
      intro P Q iP iQ dPQ un cP cQ c hcP c' hcQ zc zc' four hl
      have cB' : c ∈ B := mem_of_mem_erase (un ▸ mem_union_left _ hcP)
      have zB : z ∉ B := fun t => BV z t hz
      have zP : z ∉ P := fun t => zB (mem_of_mem_erase (un ▸ mem_union_left _ t))
      have zQ : z ∉ Q := fun t => zB (mem_of_mem_erase (un ▸ mem_union_right _ t))
      have cz : c ≠ z := fun e => zB (e ▸ cB')
      have only : ∀ t ∈ P, F.Adj z t → t = c := by
        intro t ht zt
        have tB : t ∈ B.erase x2 := un ▸ mem_union_left _ ht
        rcases four t (BY (mem_of_mem_erase tB)) zt with e | e | e
        · exact absurd e (mem_erase.1 tB).1
        · exact e
        · exact absurd hcQ (e ▸ disjoint_left.1 dPQ ht)
      set P' := ex P c z with hP'
      have iP' : Ind F P' := ind_ex iP only
      have cP' : P'.card = k := by rw [hP', card_ex hcP zP, cP]
      have dP'Q : Disjoint P' Q := by
        rw [disjoint_left]
        intro t ht
        rcases mem_ex.1 ht with rfl | ht
        exacts [zQ, disjoint_left.1 dPQ ht.2]
      have cQ_ : c ∉ Q := disjoint_left.1 dPQ hcP
      have cP'_ : c ∉ P' := fun t => (mem_ex.1 t).elim cz fun t => t.1 rfl
      have U : insert c Q ∪ P' = insert z (B.erase x2) := by
        rw [hP', ← un]
        exact un_insert hcP
      obtain ⟨iV', sV', cV', mV'⟩ := exV z x2 hz h2 so hzZ
      by_cases hcn : ∃ u ∈ ex V z x2, F.Adj c u
      swap
      · push Not at hcn
        have cg : c ∈ B.erase x2 := un ▸ mem_union_left _ hcP
        refine big z x2 hz h2 so hzZ c cg hcn P' Q iP' iQ dP'Q ?_ cP' cQ
        rw [hP', ← un]
        exact un_erase hcP cQ_ cz
      · obtain ⟨u, hu, cu⟩ := hcn
        have uB : u ∉ Q := by
          intro t
          have : u ∈ B.erase x2 := un ▸ mem_union_right _ t
          rcases mem_ex.1 hu with e | e
          exacts [(mem_erase.1 this).1 e, BV u (mem_of_mem_erase this) e.2]
        have freeQ : ∀ t ∈ Q, ¬ F.Adj c t := by
          intro t ht ct
          have tB : t ∈ B := mem_of_mem_erase (un ▸ mem_union_right _ ht)
          have uz : u ≠ z := fun e => (mem_ex.1 hu).elim
            (fun d => zB ((e.symm.trans d) ▸ h2)) fun d => d.1 e
          have tz : t ≠ z := fun e => zQ (e ▸ ht)
          have ut : u ≠ t := fun e => uB (e ▸ ht)
          have uY : u ∈ Y := sV' hu
          exact uz (h.one (BY cB') (BZ c cB') hl ⟨BY tB, ct⟩ ⟨uY, cu⟩ ⟨s.sV hz, zc.symm⟩
            ut.symm tz)
        refine heavier z x2 hz h2 so hzZ (insert c Q) P' (iQ.ins freeQ) iP' ?_ ?_ ?_ cP' lt
        · exact disjoint_insert_left.2 ⟨cP'_, dP'Q.symm⟩
        · exact U
        · rw [card_insert_of_notMem cQ_, cQ]
    by_cases hl : Hi x2 x3 x4 c
    · have hl' : ¬ Hi x2 x3 x4 c' := by
        intro hi
        have h34' : ∀ t, Hi x2 x3 x4 t → t ≠ x2 → t ≠ z → t = x3 ∨ t = x4 := fun t ht t2 _ =>
          ht.resolve_left t2
        have cz : c ≠ z := fun e => BV c cB' (e ▸ hz)
        have c'z : c' ≠ z := fun e => BV c' c'B (e ▸ hz)
        rcases h34' c hl c2 cz with e1 | e1 <;> rcases h34' c' hi c'2 c'z with e2 | e2 <;>
          rcases z34 with e3 | e3
        all_goals
          first
            | exact cc' (e1.trans e2.symm)
            | exact cz (e1.trans e3.symm)
            | exact c'z (e2.trans e3.symm)
      exact fin Q P iQ iP dPQ.symm (by rwa [union_comm]) cQ cP c' hcQ c hcP zc' zc
        (fun t ht zt => (four t ht zt).imp_right Or.symm) hl'
    · exact fin P Q iP iQ dPQ un cP cQ c hcP c' hcQ zc zc' four hl
  -- 3.4
  have deg2all : ∀ v ∈ B, (B.filter (F.Adj v)).card ≤ 2 := by
    intro v hv
    by_cases hv2 : v = x2
    swap
    · exact deg2 v hv hv2
    subst hv2
    have h1 := x2two hv
    have := h.le (BY hv) (S := nbr F V v ∪ B.filter (F.Adj v)) (by
      intro u hu
      rcases mem_union.1 hu with c | c
      · exact ⟨s.sV (mem_nbr.1 c).1, (mem_nbr.1 c).2⟩
      · exact ⟨BY (mem_filter.1 c).1, (mem_filter.1 c).2⟩)
    rw [if_neg (BZ v hv), card_union_of_disjoint] at this
    · have := bd4_le5 (x2 := v) (x3 := x3) (x4 := x4) v
      omega
    · exact disjoint_left.2 fun u c d => BV u (mem_filter.1 d).1 (mem_nbr.1 c).1
  have col : ∀ g ∈ B, ∃ P Q, Ind F P ∧ Ind F Q ∧ Disjoint P Q ∧ P ∪ Q = B.erase g ∧
      P.card = k ∧ Q.card = k := fun g hg => good g hg fun v hv _ => deg2all v hv
  -- 3.5
  have solo_out : ∀ z g : α, g ∈ B → Solo F V g z → z ∉ Z := by
    intro z g hg so
    obtain ⟨P, Q, iP, iQ, dPQ, un, cP, cQ⟩ := col g hg
    exact zout z g hg so P Q iP iQ dPQ un cP cQ
  -- a second solo vertex not adjacent to the first
  have nonb : ∀ z g : α, z ∈ V → g ∈ B → Solo F V g z → z ∉ Z → ∀ y ∈ B, Solo F V y z →
      y ≠ g → ¬ F.Adj y g → ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q →
      P ∪ Q = insert z (B.erase g) → P.card = k + 1 → Q.card = k → False := by
    intro z g hz hg so hzZ y hy soy hyg na P Q iP iQ dPQ un cP cQ
    have st := mk z g hz hg so hzZ P Q iP iQ dPQ un cP cQ
    have v0' : v0 ∈ ex V z g := mem_ex.2 (.inr ⟨fun e => hzZ (e ▸ v0Z), v0V⟩)
    obtain ⟨n1, n2, -, -⟩ := h.lemmaA hk st v0Z v0'
    have : y ∈ P ∪ Q := by
      rw [un]; exact mem_insert_of_mem (mem_erase.2 ⟨hyg, hy⟩)
    obtain ⟨t, ht⟩ : (nbr F (ex V z g) y).Nonempty := (mem_union.1 this).elim (n1 y) (n2 y)
    obtain ⟨t1, t2⟩ := mem_nbr.1 ht
    rcases mem_ex.1 t1 with e | ⟨e1, e2⟩
    · exact na (e ▸ t2)
    · exact e1 (soy.only t e2 t2)
  have lone : ∀ z g : α, z ∈ V → g ∈ B → Solo F V g z → z ∉ Z → ∀ y ∈ B, Solo F V y z →
      y ≠ g → ¬ F.Adj y g → ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q →
      P ∪ Q = B.erase g → P.card = k → Q.card = k → (∀ t ∈ P, F.Adj z t → t = y) → False := by
    intro z g hz hg so hzZ y hy soy hyg na P Q iP iQ dPQ un cP cQ only
    by_cases c : y ∈ P ∧ F.Adj z y
    · refine swapq z g hz hg so hzZ P Q iP iQ dPQ un cP cQ y c.1 only fun t ht a => ?_
      rcases mem_ex.1 ht with e | ⟨e1, e2⟩
      · exact na (e ▸ a)
      · exact e1 (soy.only t e2 a)
    · have free : ∀ t ∈ P, ¬ F.Adj z t := fun t ht a => by
        have e := only t ht a
        exact c ⟨e ▸ ht, e ▸ a⟩
      obtain ⟨i1, d1, u1, c1⟩ := addz z g hz hg P Q iP dPQ un cP free
      exact nonb z g hz hg so hzZ y hy soy hyg na _ _ i1 iQ d1 u1 c1 cQ
  have side : ∀ z g : α, ∀ P Q : Finset α, Disjoint P Q → P ∪ Q = B.erase g →
      (nbr F P z).card + (nbr F Q z).card = (nbr F (B.erase g) z).card := by
    intro z g P Q d un
    rw [← un]
    unfold nbr
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter d)]
  have notri : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, F.Adj a b → F.Adj a c → F.Adj b c → False := by
    intro a ha b hb c hc ab ac bc
    obtain ⟨g, hg, hgn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a, b, c} : Finset α).card < B.card from lt_of_le_of_lt card_le_three (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hgn
    obtain ⟨P, Q, iP, iQ, -, un, -, -⟩ := col g hg
    have m : ∀ t ∈ B, t ≠ g → t ∈ P ∨ t ∈ Q := fun t ht e => by
      have : t ∈ P ∪ Q := un ▸ mem_erase.2 ⟨e, ht⟩
      exact mem_union.1 this
    rcases m a ha (Ne.symm hgn.1) with a1 | a1 <;> rcases m b hb (Ne.symm hgn.2.1) with b1 | b1 <;>
      rcases m c hc (Ne.symm hgn.2.2) with c1 | c1
    all_goals
      first
        | exact iP _ a1 _ b1 ab
        | exact iQ _ a1 _ b1 ab
        | exact iP _ a1 _ c1 ac
        | exact iQ _ a1 _ c1 ac
        | exact iP _ b1 _ c1 bc
        | exact iQ _ b1 _ c1 bc
  have two : ∀ S ⊆ B, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → F.Adj a b) → S.card ≤ 2 := by
    intro S hS adj
    by_contra c
    obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.1 (show 2 < S.card by omega)
    exact notri a (hS ha) b (hS hb) d (hS hd) (adj a ha b hb hab) (adj a ha d hd had)
      (adj b hb d hd hbd)
  -- 2.6 for two adjacent solo vertices
  have tria : ∀ z ∈ V, z ∉ Z → ∀ y ∈ B, ∀ y' ∈ B, Solo F V y z → Solo F V y' z → F.Adj y y' →
      (((nbr F B z).erase y).erase y').card + ((B.filter (F.Adj y)).erase y').card
        + ((B.filter (F.Adj y')).erase y).card ≤ 2 → False := by
    intro z hz hzZ y hy y' hy' so so' yy hsum
    refine h.tri hk IH s (s.sV hz) (BY hy) (BY hy') hzZ (BZ y hy) (BZ y' hy') so.mem.2.symm
      so'.mem.2.symm yy _ _ _ (fun v hv a c1 c2 => ?_) (fun v hv a c1 c2 => ?_)
      (fun v hv a c1 c2 => ?_) hsum
    · refine mem_erase.2 ⟨c2, mem_erase.2 ⟨c1, mem_nbr.2 ⟨?_, a⟩⟩⟩
      exact (inVB v hv).resolve_left fun c => s.iV z hz v c a
    · refine mem_erase.2 ⟨c2, mem_filter.2 ⟨?_, a⟩⟩
      exact (inVB v hv).resolve_left fun c => c1 (so.only v c a)
    · refine mem_erase.2 ⟨c2, mem_filter.2 ⟨?_, a⟩⟩
      exact (inVB v hv).resolve_left fun c => c1 (so'.only v c a)
  have normal_nb : ∀ y ∈ B, ¬ Hi x2 x3 x4 y → ∀ y' ∈ B, F.Adj y y' →
      ((B.filter (F.Adj y)).erase y').card = 0 := by
    intro y hy hl y' hy' a
    have := low1 y hy hl (B.filter (F.Adj y)) fun u hu => ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
    rw [card_erase_of_mem (mem_filter.2 ⟨hy', a⟩)]
    omega
  have one_nb : ∀ y ∈ B, ∀ y' ∈ B, F.Adj y y' → ((B.filter (F.Adj y)).erase y').card ≤ 1 := by
    intro y hy y' hy' a
    have := deg2all y hy
    rw [card_erase_of_mem (mem_filter.2 ⟨hy', a⟩)]
    omega
  have na_card : ∀ z y y' : α, y ∈ nbr F B z → y' ∈ nbr F B z → y ≠ y' →
      (((nbr F B z).erase y).erase y').card + 2 = (nbr F B z).card := by
    intro z y y' m m' ne
    have m'' : y' ∈ (nbr F B z).erase y := mem_erase.2 ⟨ne.symm, m'⟩
    have c1 := card_erase_add_one m''
    have c2 := card_erase_add_one m
    omega
  -- section 4
  set T : α → Finset α := fun z => B.filter fun y => Solo F V y z with hT
  set f : α → ℕ := fun z =>
    (if z = x2 then 2 + (if x3 ∈ B then 1 else 0) + (if x4 ∈ B then 1 else 0) else 0)
      + (if z = x3 then 1 + (if x2 ∈ B ∧ x4 ∈ B then 1 else 0) else 0)
      + (if z = x4 then 1 + (if x2 ∈ B ∧ x3 ∈ B then 1 else 0) else 0) with hf
  have val : ∀ z ∈ V, (nbr F B z).card + (T z).card ≤ 3 + f z := by
    intro z hz
    have TB : T z ⊆ B := filter_subset _ _
    have TN : T z ⊆ nbr F B z := fun y hy => by
      obtain ⟨y1, y2⟩ := mem_filter.1 hy
      exact mem_nbr.2 ⟨y1, y2.mem.2.symm⟩
    have TNc := card_le_card TN
    have degN : (nbr F B z).card + (if z ∈ Z then 0 else 1) ≤ bd4 x2 x3 x4 z :=
      h.le (s.sV hz) fun u hu => ⟨BY (mem_nbr.1 hu).1, (mem_nbr.1 hu).2⟩
    have f2 : z = x2 → f z = 2 + (if x3 ∈ B then 1 else 0) + (if x4 ∈ B then 1 else 0) := by
      intro e
      simp [hf, e, h.h23, h.h24]
    have f3 : z = x3 → f z = 1 + (if x2 ∈ B ∧ x4 ∈ B then 1 else 0) := by
      intro e
      simp [hf, e, h.h23.symm, h.h34]
    have f4 : z = x4 → f z = 1 + (if x2 ∈ B ∧ x3 ∈ B then 1 else 0) := by
      intro e
      simp [hf, e, h.h24.symm, h.h34.symm]
    by_cases hzZ : z ∈ Z
    · have T0 : T z = ∅ := filter_eq_empty_iff.2 fun y hy so => solo_out z y hy so hzZ
      rw [T0, card_empty]
      rw [if_pos hzZ] at degN
      by_cases e2 : z = x2
      · have := f2 e2
        have := bd4_le5 (x2 := x2) (x3 := x3) (x4 := x4) z
        omega
      by_cases e3 : z = x3
      · have := f3 e3
        have := bd4_le4 (x3 := x3) (x4 := x4) e2
        omega
      by_cases e4 : z = x4
      · have := f4 e4
        have := bd4_le4 (x3 := x3) (x4 := x4) e2
        omega
      have := bd4_low (x2 := x2) (x3 := x3) (x4 := x4) (v := z) (by
        rintro (e | e | e)
        exacts [e2 e, e3 e, e4 e])
      omega
    rw [if_neg hzZ] at degN
    have mT : ∀ y ∈ T z, y ∈ B ∧ Solo F V y z := fun y hy => mem_filter.1 hy
    by_cases e2 : z = x2
    swap
    · by_cases hl : Hi x2 x3 x4 z
      swap
      · -- 4.3
        have := bd4_low hl
        by_contra hc
        have N2 : (nbr F B z).card = 2 := by omega
        obtain ⟨y, hy, y', hy', ne⟩ := one_lt_card.1 (show 1 < (T z).card by omega)
        obtain ⟨yB, so⟩ := mT y hy
        obtain ⟨y'B, so'⟩ := mT y' hy'
        by_cases a : F.Adj y y'
        · have := na_card z y y' (TN hy) (TN hy') ne
          have := one_nb y yB y' y'B a
          have := one_nb y' y'B y yB a.symm
          exact tria z hz hzZ y yB y' y'B so so' a (by omega)
        · obtain ⟨P, Q, iP, iQ, dPQ, un, cP, cQ⟩ := col y yB
          refine lone z y hz yB so hzZ y' y'B so' ne.symm (fun c => a c.symm) P Q iP iQ dPQ
            un cP cQ fun t ht zt => ?_
          have tB : t ∈ B.erase y := un ▸ mem_union_left _ ht
          have tN : t ∈ (nbr F B z).erase y :=
            mem_erase.2 ⟨(mem_erase.1 tB).1, mem_nbr.2 ⟨mem_of_mem_erase tB, zt⟩⟩
          have y'N : y' ∈ (nbr F B z).erase y := mem_erase.2 ⟨ne.symm, TN hy'⟩
          have : ((nbr F B z).erase y).card ≤ 1 := by
            rw [card_erase_of_mem (TN hy)]; omega
          exact card_le_one.1 this t tN y' y'N
      · -- 4.4
        have z34 : z = x3 ∨ z = x4 := hl.resolve_left e2
        have N3 : (nbr F B z).card ≤ 3 := by
          have := bd4_le4 (x3 := x3) (x4 := x4) e2
          omega
        have f1 : 1 ≤ f z := by
          rcases z34 with e | e
          · rw [f3 e]; omega
          · rw [f4 e]; omega
        by_contra hc
        have N3' : (nbr F B z).card = 3 := by omega
        have Tadj : ∀ a ∈ T z, ∀ b ∈ T z, a ≠ b → F.Adj a b := by
          intro y hy y' hy' ne
          by_contra a
          obtain ⟨yB, so⟩ := mT y hy
          obtain ⟨y'B, so'⟩ := mT y' hy'
          obtain ⟨u, hu⟩ : ∃ u, ((nbr F B z).erase y).erase y' = {u} := by
            refine card_eq_one.1 ?_
            have := na_card z y y' (TN hy) (TN hy') ne
            omega
          have mu : u ∈ ((nbr F B z).erase y).erase y' := hu ▸ mem_singleton_self u
          have uy : u ≠ y := (mem_erase.1 (mem_of_mem_erase mu)).1
          obtain ⟨P, Q, iP, iQ, dPQ, un, cP, cQ⟩ := col y yB
          have go : ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = B.erase y →
              P.card = k → Q.card = k → u ∉ P → False := by
            intro P Q iP iQ dPQ un cP cQ uP
            refine lone z y hz yB so hzZ y' y'B so' ne.symm (fun c => a c.symm) P Q iP iQ dPQ
              un cP cQ fun t ht zt => ?_
            have tB : t ∈ B.erase y := un ▸ mem_union_left _ ht
            by_contra c
            have : t ∈ ((nbr F B z).erase y).erase y' := mem_erase.2 ⟨c, mem_erase.2
              ⟨(mem_erase.1 tB).1, mem_nbr.2 ⟨mem_of_mem_erase tB, zt⟩⟩⟩
            rw [hu, mem_singleton] at this
            exact uP (this ▸ ht)
          by_cases uP : u ∈ P
          · exact go Q P iQ iP dPQ.symm (by rwa [union_comm]) cQ cP
              (disjoint_left.1 dPQ uP)
          · exact go P Q iP iQ dPQ un cP cQ uP
        have T2 := two (T z) TB Tadj
        obtain ⟨y, hy, y', hy', ne⟩ := one_lt_card.1 (show 1 < (T z).card by omega)
        obtain ⟨yB, so⟩ := mT y hy
        obtain ⟨y'B, so'⟩ := mT y' hy'
        have a := Tadj y hy y' hy' ne
        have hna := na_card z y y' (TN hy) (TN hy') ne
        have h1 := one_nb y yB y' y'B a
        have h2 := one_nb y' y'B y yB a.symm
        have hi : Hi x2 x3 x4 y := by
          by_contra c
          have := normal_nb y yB c y' y'B a
          exact tria z hz hzZ y yB y' y'B so so' a (by omega)
        have hi' : Hi x2 x3 x4 y' := by
          by_contra c
          have := normal_nb y' y'B c y yB a.symm
          exact tria z hz hzZ y yB y' y'B so so' a (by omega)
        have yz : y ≠ z := fun e => BV y yB (e ▸ hz)
        have y'z : y' ≠ z := fun e => BV y' y'B (e ▸ hz)
        have key : f z = 2 := by
          rcases z34 with e | e
          · have m : ∀ t, Hi x2 x3 x4 t → t ≠ z → t = x2 ∨ t = x4 := fun t ht tz =>
              ht.imp_right fun c => c.resolve_left fun d => tz (d.trans e.symm)
            have : x2 ∈ B ∧ x4 ∈ B := by
              rcases m y hi yz with e1 | e1 <;> rcases m y' hi' y'z with e5 | e5
              · exact absurd (e1.trans e5.symm) ne
              · exact ⟨e1 ▸ yB, e5 ▸ y'B⟩
              · exact ⟨e5 ▸ y'B, e1 ▸ yB⟩
              · exact absurd (e1.trans e5.symm) ne
            rw [f3 e, if_pos this]
          · have m : ∀ t, Hi x2 x3 x4 t → t ≠ z → t = x2 ∨ t = x3 := fun t ht tz =>
              ht.imp_right fun c => c.resolve_right fun d => tz (d.trans e.symm)
            have : x2 ∈ B ∧ x3 ∈ B := by
              rcases m y hi yz with e1 | e1 <;> rcases m y' hi' y'z with e5 | e5
              · exact absurd (e1.trans e5.symm) ne
              · exact ⟨e1 ▸ yB, e5 ▸ y'B⟩
              · exact ⟨e5 ▸ y'B, e1 ▸ yB⟩
              · exact absurd (e1.trans e5.symm) ne
            rw [f4 e, if_pos this]
        omega
    -- 4.5
    have N4 : (nbr F B z).card ≤ 4 := by
      have := bd4_le5 (x2 := x2) (x3 := x3) (x4 := x4) z
      omega
    have fz := f2 e2
    by_cases both : x3 ∈ B ∧ x4 ∈ B
    · rw [if_pos both.1, if_pos both.2] at fz
      by_contra hc
      have N4' : (nbr F B z).card = 4 := by omega
      have TeqN : T z = nbr F B z := eq_of_subset_of_card_le TN (by omega)
      have solo : ∀ y ∈ nbr F B z, y ∈ B ∧ Solo F V y z := fun y hy => mT y (TeqN.symm ▸ hy)
      -- every vertex of `N(z)` has a high neighbour in `N(z)` that is alone in its class
      have K : ∀ n ∈ nbr F B z, ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q →
          P ∪ Q = B.erase n → P.card = k → Q.card = k → (nbr F P z).card ≤ 1 →
          ∃ q ∈ nbr F P z, F.Adj q n ∧ (q = x3 ∨ q = x4) := by
        intro n hn P Q iP iQ dPQ un cP cQ le
        obtain ⟨nB, son⟩ := solo n hn
        -- a vertex of `N(z)` away from `n` and `q`
        have other : ∀ q : α, (B.filter (F.Adj n)).card ≤ 2 →
            (q ∈ nbr F B z → q ≠ n → F.Adj n q) →
            q ∈ nbr F B z → q ≠ n → ∃ y ∈ nbr F B z, y ≠ n ∧ y ≠ q ∧ ¬ F.Adj y n := by
          intro q d2 aq hq qn
          by_contra c
          push Not at c
          have : ((nbr F B z).erase n).erase q ⊆ (B.filter (F.Adj n)).erase q := by
            intro y hy
            obtain ⟨y1, y2⟩ := mem_erase.1 hy
            obtain ⟨y3, y4⟩ := mem_erase.1 y2
            exact mem_erase.2 ⟨y1, mem_filter.2 ⟨(mem_nbr.1 y4).1, (c y y4 y3 y1).symm⟩⟩
          have c1 := card_le_card this
          have c2 := na_card z n q hn hq qn.symm
          rw [card_erase_of_mem (mem_filter.2 ⟨(mem_nbr.1 hq).1, aq hq qn⟩)] at c1
          omega
        have sub : ∀ t ∈ P, F.Adj z t → t ∈ nbr F B z := fun t ht a => by
          have : t ∈ B.erase n := un ▸ mem_union_left _ ht
          exact mem_nbr.2 ⟨mem_of_mem_erase this, a⟩
        rcases (nbr F P z).eq_empty_or_nonempty with e | ⟨q, hq⟩
        · exfalso
          have free : ∀ t ∈ P, ¬ F.Adj z t := fun t ht a => by
            have : t ∈ nbr F P z := mem_nbr.2 ⟨ht, a⟩
            rw [e] at this
            exact notMem_empty _ this
          obtain ⟨y, hy, yn, na⟩ : ∃ y ∈ nbr F B z, y ≠ n ∧ ¬ F.Adj y n := by
            by_contra c
            push Not at c
            have : (nbr F B z).erase n ⊆ B.filter (F.Adj n) := fun y hy => by
              obtain ⟨y1, y2⟩ := mem_erase.1 hy
              exact mem_filter.2 ⟨(mem_nbr.1 y2).1, (c y y2 y1).symm⟩
            have c1 := card_le_card this
            rw [card_erase_of_mem hn] at c1
            have := deg2all n nB
            omega
          obtain ⟨yB, soy⟩ := solo y hy
          obtain ⟨i1, d1, u1, c1⟩ := addz z n hz nB P Q iP dPQ un cP free
          exact nonb z n hz nB son hzZ y yB soy yn na _ _ i1 iQ d1 u1 c1 cQ
        obtain ⟨qP, zq⟩ := mem_nbr.1 hq
        have qN := sub q qP zq
        have qg : q ∈ B.erase n := un ▸ mem_union_left _ qP
        have qn : q ≠ n := (mem_erase.1 qg).1
        obtain ⟨qB, soq⟩ := solo q qN
        have only : ∀ t ∈ P, F.Adj z t → t = q := fun t ht a =>
          card_le_one.1 le t (mem_nbr.2 ⟨ht, a⟩) q hq
        have qa : F.Adj q n := by
          by_contra na
          refine swapq z n hz nB son hzZ P Q iP iQ dPQ un cP cQ q qP only fun t ht a => ?_
          rcases mem_ex.1 ht with e | ⟨e1, e2⟩
          · exact na (e ▸ a)
          · exact e1 (soq.only t e2 a)
        refine ⟨q, hq, qa, ?_⟩
        by_contra c
        rw [not_or] at c
        have hl : ¬ Hi x2 x3 x4 q := by
          rintro (d | d | d)
          · exact BV q qB ((d.trans e2.symm) ▸ hz)
          · exact c.1 d
          · exact c.2 d
        have zP : z ∉ P := fun t => BV z (mem_of_mem_erase (un ▸ mem_union_left _ t)) hz
        have zQ : z ∉ Q := fun t => BV z (mem_of_mem_erase (un ▸ mem_union_right _ t)) hz
        -- `q` has no neighbour in `Q`
        have freeQ : ∀ t ∈ Q, ¬ F.Adj q t := by
          intro t ht a
          have tg : t ∈ B.erase n := un ▸ mem_union_right _ ht
          have := low1 q qB hl {n, t} (by
            intro u hu
            rcases mem_insert.1 hu with e | e
            · exact ⟨e ▸ nB, e ▸ qa⟩
            · rw [mem_singleton] at e
              exact ⟨e ▸ mem_of_mem_erase tg, e ▸ a⟩)
          rw [card_pair (mem_erase.1 tg).1.symm] at this
          omega
        obtain ⟨y, hy, yn, yq, na⟩ := other q (deg2all n nB) (fun _ _ => qa.symm) qN qn
        obtain ⟨yB, soy⟩ := solo y hy
        have yQ : y ∈ Q := by
          have : y ∈ P ∪ Q := un ▸ mem_erase.2 ⟨yn, yB⟩
          refine (mem_union.1 this).resolve_left fun c => yq (only y c ?_)
          exact soy.mem.2.symm
        have cqP : q ∉ Q := disjoint_left.1 dPQ qP
        have i1 : Ind F (insert q Q) := iQ.ins freeQ
        have i2 : Ind F (ex P q z) := ind_ex iP only
        have d1 : Disjoint (insert q Q) (ex P q z) := by
          refine disjoint_insert_left.2 ⟨fun t => ?_, ?_⟩
          · rcases mem_ex.1 t with t | t
            · exact zP (t ▸ qP)
            · exact t.1 rfl
          · rw [disjoint_left]
            intro t ht c
            rcases mem_ex.1 c with c | c
            · exact zQ (c ▸ ht)
            · exact disjoint_left.1 dPQ c.2 ht
        have u1 : insert q Q ∪ ex P q z = insert z (B.erase n) := by
          rw [← un]
          exact un_insert qP
        exact nonb z n hz nB son hzZ y yB soy yn na _ _ i1 i2 d1 u1
          (by rw [card_insert_of_notMem cqP, cQ]) (by rw [card_ex qP zP, cP])
      -- choose the class with at most one neighbour of `z`
      have K' : ∀ n ∈ nbr F B z, ∃ P Q : Finset α, Ind F P ∧ Ind F Q ∧ Disjoint P Q ∧
          P ∪ Q = B.erase n ∧ P.card = k ∧ Q.card = k ∧
          ∃ q, nbr F P z = {q} ∧ q ∈ nbr F B z ∧ F.Adj q n ∧ (q = x3 ∨ q = x4) := by
        intro n hn
        obtain ⟨nB, -⟩ := solo n hn
        obtain ⟨P, Q, iP, iQ, dPQ, un, cP, cQ⟩ := col n nB
        have sum := side z n P Q dPQ un
        have le3 : (nbr F (B.erase n) z).card ≤ 3 := by
          have : nbr F (B.erase n) z = (nbr F B z).erase n := filter_erase _ _ _
          rw [this, card_erase_of_mem hn]
          omega
        have go : ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = B.erase n →
            P.card = k → Q.card = k → (nbr F P z).card ≤ 1 → ∃ P Q : Finset α, Ind F P ∧
            Ind F Q ∧ Disjoint P Q ∧ P ∪ Q = B.erase n ∧ P.card = k ∧ Q.card = k ∧
            ∃ q, nbr F P z = {q} ∧ q ∈ nbr F B z ∧ F.Adj q n ∧ (q = x3 ∨ q = x4) := by
          intro P Q iP iQ dPQ un cP cQ le
          obtain ⟨q, hq, qa, q34⟩ := K n hn P Q iP iQ dPQ un cP cQ le
          have : q ∈ B.erase n := un ▸ mem_union_left _ (mem_nbr.1 hq).1
          exact ⟨P, Q, iP, iQ, dPQ, un, cP, cQ, q,
            eq_singleton_iff_unique_mem.2 ⟨hq, fun t ht => card_le_one.1 le t ht q hq⟩,
            mem_nbr.2 ⟨mem_of_mem_erase this, (mem_nbr.1 hq).2⟩, qa, q34⟩
        rcases (show (nbr F P z).card ≤ 1 ∨ (nbr F Q z).card ≤ 1 by omega) with le | le
        · exact go P Q iP iQ dPQ un cP cQ le
        · exact go Q P iQ iP dPQ.symm (by rwa [union_comm]) cQ cP le
      obtain ⟨n0, hn0⟩ := card_pos.1 (show 0 < (nbr F B z).card by omega)
      obtain ⟨-, -, -, -, -, -, -, -, q, -, qN, -, q34⟩ := K' n0 hn0
      obtain ⟨-, -, -, -, -, -, -, -, q', -, q'N, q'q, q'34⟩ := K' q qN
      have q'ne : q' ≠ q := fun e => F.irrefl (e ▸ q'q)
      have m34 : x3 ∈ nbr F B z ∧ x4 ∈ nbr F B z ∧ F.Adj x3 x4 := by
        rcases q34 with e | e <;> rcases q'34 with e' | e'
        · exact absurd (e'.trans e.symm) q'ne
        · exact ⟨e ▸ qN, e' ▸ q'N, by rw [← e, ← e']; exact q'q.symm⟩
        · exact ⟨e' ▸ q'N, e ▸ qN, by rw [← e, ← e']; exact q'q⟩
        · exact absurd (e'.trans e.symm) q'ne
      obtain ⟨m3, m4, a34⟩ := m34
      -- the other two vertices of `N(z)`
      obtain ⟨p, p', pp, hpp⟩ : ∃ p p', p ≠ p' ∧ ((nbr F B z).erase x3).erase x4 = {p, p'} := by
        refine card_eq_two.1 ?_
        have := na_card z x3 x4 m3 m4 h.h34
        omega
      have hp : p ∈ ((nbr F B z).erase x3).erase x4 := hpp ▸ mem_insert_self _ _
      have hp' : p' ∈ ((nbr F B z).erase x3).erase x4 :=
        hpp ▸ mem_insert_of_mem (mem_singleton_self _)
      have mp : p ∈ nbr F B z ∧ p ≠ x3 ∧ p ≠ x4 := by
        obtain ⟨a1, a2⟩ := mem_erase.1 hp
        exact ⟨(mem_erase.1 a2).2, (mem_erase.1 a2).1, a1⟩
      have mp' : p' ∈ nbr F B z ∧ p' ≠ x3 ∧ p' ≠ x4 := by
        obtain ⟨a1, a2⟩ := mem_erase.1 hp'
        exact ⟨(mem_erase.1 a2).2, (mem_erase.1 a2).1, a1⟩
      -- no vertex has three neighbours in `B`
      have three : ∀ v ∈ B, ∀ a b c : α, a ∈ B → b ∈ B → c ∈ B → a ≠ b → a ≠ c → b ≠ c →
          F.Adj v a → F.Adj v b → F.Adj v c → False := by
        intro v hv a b c ha hb hc ab ac bc va vb vc
        have h1 := card_le_card (show ({a, b, c} : Finset α) ⊆ B.filter (F.Adj v) by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> exact mem_filter.2 ⟨‹_›, ‹_›⟩)
        rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc] at h1
        have := deg2all v hv
        omega
      have B3 := (mem_nbr.1 m3).1
      have B4 := (mem_nbr.1 m4).1
      have pB := (mem_nbr.1 mp.1).1
      have p'B := (mem_nbr.1 mp'.1).1
      -- `u ∈ {x3, x4}` is next to `p`, the other one `w` next to `p'`
      have fin : ∀ u w a b : α, u ∈ nbr F B z → w ∈ nbr F B z → F.Adj u w → a ∈ nbr F B z →
          b ∈ nbr F B z → a ≠ b → a ≠ u → a ≠ w → b ≠ u → b ≠ w → F.Adj u a → F.Adj w b →
          (∀ q : α, q = x3 ∨ q = x4 → q = u ∨ q = w) → False := by
        intro u w a b mu mw uw ma mb ab au aw bu bw ua wb which
        obtain ⟨P, Q, iP, iQ, dPQ, un, cP, cQ, q, hq, -, qa, q34⟩ := K' a ma
        have uB := (mem_nbr.1 mu).1
        have wB := (mem_nbr.1 mw).1
        have aB := (mem_nbr.1 ma).1
        have bB := (mem_nbr.1 mb).1
        have uwne : u ≠ w := fun e => F.irrefl (e ▸ uw)
        have qu : q = u := by
          refine (which q q34).resolve_right fun e => ?_
          exact three w wB u a b uB aB bB au.symm bu.symm ab uw.symm (e ▸ qa) wb
        have uP : u ∈ P := (mem_nbr.1 (hq.symm ▸ mem_singleton_self q : q ∈ nbr F P z)).1
          |> fun c => qu ▸ c
        have mem : ∀ t ∈ B, t ≠ a → t ∈ P ∨ t ∈ Q := fun t ht e => by
          have : t ∈ P ∪ Q := un ▸ mem_erase.2 ⟨e, ht⟩
          exact mem_union.1 this
        have wQ : w ∈ Q := (mem w wB aw.symm).resolve_left fun c => iP u uP w c uw
        have bP : b ∈ P := (mem b bB ab.symm).resolve_right fun c => iQ w wQ b c wb
        have : b ∈ nbr F P z := mem_nbr.2 ⟨bP, (mem_nbr.1 mb).2⟩
        rw [hq, mem_singleton] at this
        exact bu (this.trans qu)
      have high : ∀ n ∈ nbr F B z, F.Adj x3 n ∨ F.Adj x4 n := by
        intro n hn
        obtain ⟨-, -, -, -, -, -, -, -, r, -, -, ra, r34⟩ := K' n hn
        rcases r34 with e | e
        · exact .inl (e ▸ ra)
        · exact .inr (e ▸ ra)
      have x34p : ∀ q : α, q = x3 ∨ q = x4 → q = x3 ∨ q = x4 := fun _ c => c
      have x43p : ∀ q : α, q = x3 ∨ q = x4 → q = x4 ∨ q = x3 := fun _ c => c.symm
      rcases high p mp.1 with a3 | a4 <;> rcases high p' mp'.1 with b3 | b4
      · exact three x3 B3 x4 p p' B4 pB p'B mp.2.2.symm mp'.2.2.symm pp a34 a3 b3
      · exact fin x3 x4 p p' m3 m4 a34 mp.1 mp'.1 pp mp.2.1 mp.2.2 mp'.2.1 mp'.2.2 a3 b4 x34p
      · exact fin x4 x3 p p' m4 m3 a34.symm mp.1 mp'.1 pp mp.2.2 mp.2.1 mp'.2.2 mp'.2.1 a4 b3 x43p
      · exact three x4 B4 x3 p p' B3 pB p'B mp.2.1.symm mp'.2.1.symm pp a34.symm a4 b4
    · -- not both `x₃`, `x₄` in `B`: solo vertices are pairwise adjacent
      have Tadj : ∀ a ∈ T z, ∀ b ∈ T z, a ≠ b → F.Adj a b := by
        intro y hy y' hy' ne
        by_contra a
        obtain ⟨yB, so⟩ := mT y hy
        obtain ⟨y'B, so'⟩ := mT y' hy'
        obtain ⟨P, Q, iP, iQ, dPQ, un, cP, cQ⟩ := col y yB
        have le3 : (nbr F (B.erase y) z).card ≤ 3 := by
          have : nbr F (B.erase y) z = (nbr F B z).erase y := filter_erase _ _ _
          rw [this, card_erase_of_mem (TN hy)]
          omega
        have go : ∀ P Q : Finset α, Ind F P → Ind F Q → Disjoint P Q → P ∪ Q = B.erase y →
            P.card = k → Q.card = k → (nbr F P z).card ≤ 1 → False := by
          intro P Q iP iQ dPQ un cP cQ le
          have zP : z ∉ P := fun t => BV z (mem_of_mem_erase (un ▸ mem_union_left _ t)) hz
          have zQ : z ∉ Q := fun t => BV z (mem_of_mem_erase (un ▸ mem_union_right _ t)) hz
          rcases (nbr F P z).eq_empty_or_nonempty with e | ⟨c, hc⟩
          · refine lone z y hz yB so hzZ y' y'B so' ne.symm (fun d => a d.symm) P Q iP iQ dPQ
              un cP cQ fun t ht zt => ?_
            have : t ∈ nbr F P z := mem_nbr.2 ⟨ht, zt⟩
            rw [e] at this
            exact absurd this (notMem_empty _)
          obtain ⟨cP', zc⟩ := mem_nbr.1 hc
          have only : ∀ t ∈ P, F.Adj z t → t = c := fun t ht d =>
            card_le_one.1 le t (mem_nbr.2 ⟨ht, d⟩) c hc
          by_cases cy : c = y'
          · exact lone z y hz yB so hzZ y' y'B so' ne.symm (fun d => a d.symm) P Q iP iQ dPQ
              un cP cQ fun t ht d => (only t ht d).trans cy
          have cg : c ∈ B.erase y := un ▸ mem_union_left _ cP'
          have cB' : c ∈ B := mem_of_mem_erase cg
          have y'Q : y' ∈ Q := by
            have : y' ∈ P ∪ Q := un ▸ mem_erase.2 ⟨ne.symm, y'B⟩
            exact (mem_union.1 this).resolve_left fun d => cy (only y' d so'.mem.2.symm).symm
          obtain ⟨w, hw, cw⟩ : ∃ w ∈ ex V z y, F.Adj c w := by
            by_contra d
            push Not at d
            exact swapq z y hz yB so hzZ P Q iP iQ dPQ un cP cQ c cP' only d
          have cQ_ : c ∉ Q := disjoint_left.1 dPQ cP'
          have iP2 : Ind F (ex P c z) := ind_ex iP only
          have cP2 : (ex P c z).card = k := by rw [card_ex cP' zP, cP]
          have cz : c ≠ z := fun d => zP (d ▸ cP')
          have cP2n : c ∉ ex P c z := fun t => (mem_ex.1 t).elim cz fun t => t.1 rfl
          have d2 : Disjoint (ex P c z) Q := by
            rw [disjoint_left]
            intro t ht
            rcases mem_ex.1 ht with rfl | ht
            exacts [zQ, disjoint_left.1 dPQ ht.2]
          by_cases nQ : ∀ t ∈ Q, ¬ F.Adj c t
          · have u1 : insert c Q ∪ ex P c z = insert z (B.erase y) := by
              rw [← un]
              exact un_insert cP'
            exact nonb z y hz yB so hzZ y' y'B so' ne.symm (fun d => a d.symm) _ _ (iQ.ins nQ) iP2
              (disjoint_insert_left.2 ⟨cP2n, d2.symm⟩) u1
              (by rw [card_insert_of_notMem cQ_, cQ]) cP2
          push Not at nQ
          obtain ⟨c1, c1Q, cc1⟩ := nQ
          have c1g : c1 ∈ B.erase y := un ▸ mem_union_right _ c1Q
          have c1B : c1 ∈ B := mem_of_mem_erase c1g
          -- `c` has the three neighbours `z`, `w`, `c1`
          have zc1 : z ≠ c1 := fun d => zQ (d ▸ c1Q)
          have wz : w ≠ z := fun d => by
            rcases mem_ex.1 hw with t | t
            · exact BV y yB ((t.symm.trans d) ▸ hz)
            · exact t.1 d
          have wc1 : w ≠ c1 := fun d => by
            rcases mem_ex.1 hw with t | t
            · exact (mem_erase.1 c1g).1 (d.symm.trans t)
            · exact BV c1 c1B (d ▸ t.2)
          have wY : w ∈ Y := (exV z y hz yB so hzZ).2.1 hw
          have deg3c : ∀ t ∈ Y, F.Adj c t → t = z ∨ t = w ∨ t = c1 := by
            intro t ht d
            by_contra e
            rw [not_or, not_or] at e
            have := h.le (BY cB') (S := {t, z, w, c1}) (by
              intro u hu
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl
              exacts [⟨ht, d⟩, ⟨s.sV hz, zc.symm⟩, ⟨wY, cw⟩, ⟨BY c1B, cc1⟩])
            rw [if_neg (BZ c cB'), card_insert_of_notMem (by simp [e.1, e.2.1, e.2.2]),
              card_insert_of_notMem (by simp [wz.symm, zc1]), card_pair wc1] at this
            have := bd4_le4 (x3 := x3) (x4 := x4) (v := c) (x2 := x2)
              (fun d => BV c cB' ((d.trans e2.symm) ▸ hz))
            omega
          have cHi : Hi x2 x3 x4 c := by
            by_contra hl
            have := h.one (BY cB') (BZ c cB') hl ⟨s.sV hz, zc.symm⟩ ⟨wY, cw⟩ ⟨BY c1B, cc1⟩
              wz.symm zc1
            exact wc1 this
          have only1 : ∀ t ∈ Q, F.Adj c t → t = c1 := by
            intro t ht d
            have tg : t ∈ B.erase y := un ▸ mem_union_right _ ht
            rcases deg3c t (BY (mem_of_mem_erase tg)) d with e | e | e
            · exact absurd (e ▸ ht) zQ
            · rcases mem_ex.1 hw with m | m
              · exact absurd (e.trans m) (mem_erase.1 tg).1
              · exact absurd m.2 (e ▸ BV t (mem_of_mem_erase tg))
            · exact e
          have iQ2 : Ind F (ex Q c1 c) := ind_ex iQ only1
          have cQ2 : (ex Q c1 c).card = k := by rw [card_ex c1Q cQ_, cQ]
          have cc1ne : c ≠ c1 := fun d => cQ_ (d ▸ c1Q)
          have c1P : c1 ∉ P := fun d => disjoint_left.1 dPQ d c1Q
          have c1P2 : c1 ∉ ex P c z := fun t => (mem_ex.1 t).elim zc1.symm fun t => c1P t.2
          have c1Q2 : c1 ∉ ex Q c1 c := fun t => (mem_ex.1 t).elim cc1ne.symm fun t => t.1 rfl
          have d3 : Disjoint (ex P c z) (ex Q c1 c) := by
            rw [disjoint_left]
            intro t ht d
            rcases mem_ex.1 d with d | d
            · exact cP2n (d ▸ ht)
            · exact disjoint_left.1 d2 ht d.2
          by_cases nV' : ∀ t ∈ ex V z y, ¬ F.Adj c1 t
          · refine big z y hz yB so hzZ c1 c1g nV' _ _ iP2 iQ2 d3 ?_ cP2 cQ2
            rw [← un]
            exact un_cycle' cP' zc1 cc1ne c1P
          push Not at nV'
          obtain ⟨w', hw', c1w⟩ := nV'
          have c1l : ¬ Hi x2 x3 x4 c1 := by
            intro hi
            have ne2 : ∀ t ∈ B, t ≠ x2 := fun t ht d => BV t ht ((d.trans e2.symm) ▸ hz)
            have m1 := cHi.resolve_left (ne2 c cB')
            have m2 := hi.resolve_left (ne2 c1 c1B)
            refine both ?_
            rcases m1 with e1 | e1 <;> rcases m2 with e5 | e5
            · exact absurd (e1.trans e5.symm) cc1ne
            · exact ⟨e1 ▸ cB', e5 ▸ c1B⟩
            · exact ⟨e5 ▸ c1B, e1 ▸ cB'⟩
            · exact absurd (e1.trans e5.symm) cc1ne
          have cw' : c ≠ w' := fun d => by
            rcases mem_ex.1 hw' with t | t
            · exact (mem_erase.1 cg).1 (d.trans t)
            · exact BV c cB' (d ▸ t.2)
          have w'Y : w' ∈ Y := (exV z y hz yB so hzZ).2.1 hw'
          have only2 : ∀ t ∈ Y, F.Adj c1 t → t = c ∨ t = w' := by
            intro t ht d
            refine or_iff_not_imp_left.2 fun e => ?_
            exact h.one (BY c1B) (BZ c1 c1B) c1l ⟨BY cB', cc1.symm⟩ ⟨ht, d⟩ ⟨w'Y, c1w⟩
              (Ne.symm e) cw'
          obtain ⟨v, hv⟩ := BnV c1 c1B
          obtain ⟨vV, c1v⟩ := mem_nbr.1 hv
          have vw : v = w' := (only2 v (s.sV vV) c1v).resolve_left fun d => BV c cB' (d ▸ vV)
          have w'V : w' ∈ V := vw ▸ vV
          have w'z : w' ≠ z := by
            rcases mem_ex.1 hw' with t | t
            · exact absurd w'V (t ▸ BV y yB)
            · exact t.1
          have free1 : ∀ t ∈ ex P c z, ¬ F.Adj c1 t := by
            intro t ht d
            have tY : t ∈ Y := by
              rcases mem_ex.1 ht with e | e
              · exact e ▸ s.sV hz
              · exact BY (mem_of_mem_erase (un ▸ mem_union_left _ e.2 : t ∈ B.erase y))
            rcases only2 t tY d with e | e
            · exact cP2n (e ▸ ht)
            · rcases mem_ex.1 ht with m | m
              · exact w'z (e.symm.trans m)
              · exact BV t (mem_of_mem_erase (un ▸ mem_union_left _ m.2 : t ∈ B.erase y))
                  (e ▸ w'V)
          have u1 : insert c1 (ex P c z) ∪ ex Q c1 c = insert z (B.erase y) := by
            rw [← un]
            exact un_cycle cP' c1Q
          have y'c1 : y' ≠ c1 := fun d => by
            have m : w' ∈ V := w'V
            exact w'z (so'.only w' m (d ▸ c1w))
          exact nonb z y hz yB so hzZ y' y'B so' ne.symm (fun d => a d.symm) _ _
            (iP2.ins free1) iQ2 (disjoint_insert_left.2 ⟨c1Q2, d3⟩) u1
            (by rw [card_insert_of_notMem c1P2, cP2]) cQ2
        have sum := side z y P Q dPQ un
        rcases (show (nbr F P z).card ≤ 1 ∨ (nbr F Q z).card ≤ 1 by omega) with le | le
        · exact go P Q iP iQ dPQ un cP cQ le
        · exact go Q P iQ iP dPQ.symm (by rwa [union_comm]) cQ cP le
      have T2 := two (T z) TB Tadj
      by_contra hc
      have nob : ¬ x3 ∈ B ∨ ¬ x4 ∈ B := by
        rcases Classical.em (x3 ∈ B) with m | m
        · exact .inr fun n => both ⟨m, n⟩
        · exact .inl m
      have N4' : (nbr F B z).card = 4 := by
        split_ifs at fz <;> omega
      have T2' : (T z).card = 2 := by omega
      have no : x3 ∉ B ∧ x4 ∉ B := by
        constructor <;> intro m
        · rw [if_pos m] at fz; omega
        · rw [if_pos m] at fz; omega
      obtain ⟨y, hy, y', hy', ne⟩ := one_lt_card.1 (show 1 < (T z).card by omega)
      obtain ⟨yB, so⟩ := mT y hy
      obtain ⟨y'B, so'⟩ := mT y' hy'
      have a := Tadj y hy y' hy' ne
      have low : ∀ t ∈ B, ¬ Hi x2 x3 x4 t := by
        rintro t tB (e | e | e)
        · exact BV t tB ((e.trans e2.symm) ▸ hz)
        · exact no.1 (e ▸ tB)
        · exact no.2 (e ▸ tB)
      have := na_card z y y' (TN hy) (TN hy') ne
      have := normal_nb y yB (low y yB) y' y'B a
      have := normal_nb y' y'B (low y' y'B) y yB a.symm
      exact tria z hz hzZ y yB y' y'B so so' a (by omega)
  -- section 5
  have sumN : ∑ z ∈ V, (nbr F B z).card = ∑ y ∈ B, (nbr F V y).card := by
    unfold nbr
    simp only [card_filter]
    rw [sum_comm]
    simp only [F.adj_comm]
  have sumT : ∑ z ∈ V, (T z).card = ∑ y ∈ B, (V.filter fun z => Solo F V y z).card := by
    simp only [hT, card_filter]
    rw [sum_comm]
  have low : ∀ y ∈ B, 2 ≤ (nbr F V y).card + (V.filter fun z => Solo F V y z).card := by
    intro y hy
    have h1 := card_pos.2 (BnV y hy)
    by_cases c : (nbr F V y).card = 1
    · obtain ⟨z, hz⟩ := card_eq_one.1 c
      have so : Solo F V y z := hz
      have : 0 < (V.filter fun z => Solo F V y z).card :=
        card_pos.2 ⟨z, mem_filter.2 ⟨so.mem.1, so⟩⟩
      omega
    · omega
  have lower : 2 * B.card ≤ ∑ z ∈ V, ((nbr F B z).card + (T z).card) := by
    rw [sum_add_distrib, sumN, sumT, ← sum_add_distrib, mul_comm]
    exact card_nsmul_le_sum _ _ 2 low
  have fsum : ∑ z ∈ V, f z ≤ 4 := excess_le fun v a b => BV v b a
  have upper : ∑ z ∈ V, ((nbr F B z).card + (T z).card) ≤ 3 * k + 4 := by
    refine le_trans (sum_le_sum val) ?_
    rw [sum_add_distrib, sum_const, s.cV, smul_eq_mul]
    omega
  omega

/-- the rooted statement passes from class size `k - 1` to `k` -/
theorem rootedFour_step (k : ℕ) (hk : 3 ≤ k) (IH : RootedFour α (k - 1)) : RootedFour α k := by
  intro F Y Z x2 x3 x4 h23 h24 h34 hZ hZne hdeg hov
  obtain ⟨d, n0, hd⟩ := hov
  by_contra hno
  have n03 : n0 < 3 := hd.hn
  have cY : Y.card = 3 * k + 1 := by
    rw [card_eq_sum_card_fiberwise (f := d) (t := range 3) fun v hv => mem_range.2 (hd.lt v hv)]
    change ∑ n ∈ range 3, (cls Y d n).card = _
    rw [sum_congr rfl fun n hn => hd.card n (mem_range.1 hn), sum_add_distrib, sum_const,
      sum_ite_eq', if_pos (mem_range.2 n03), card_range, smul_eq_mul]
  have cx : Cx F Y Z x2 x3 x4 k := by
    refine ⟨h23, h24, h34, hZ, hZne, hdeg, cY, fun z hz so => hno ⟨z, hz, ?_⟩⟩
    obtain ⟨P, Q, R, iP, iQ, iR, sP, sQ, sR, d1, d2, d3, c1, c2, c3⟩ := so
    have un : P ∪ Q ∪ R = Y.erase z := by
      refine eq_of_subset_of_card_le (union_subset (union_subset sP sQ) sR) ?_
      rw [card_union_of_disjoint (disjoint_union_left.2 ⟨d2, d3⟩), card_union_of_disjoint d1,
        card_erase_of_mem (hZ hz), c1, c2, c3, cY]
      omega
    have nQP : ∀ v ∈ Q, v ∉ P := fun v hv c => disjoint_left.1 d1 c hv
    have nRP : ∀ v ∈ R, v ∉ P := fun v hv c => disjoint_left.1 d2 c hv
    have nRQ : ∀ v ∈ R, v ∉ Q := fun v hv c => disjoint_left.1 d3 c hv
    have mem : ∀ v ∈ Y.erase z, v ∈ P ∨ v ∈ Q ∨ v ∈ R := fun v hv => by
      rw [← un] at hv
      simpa [or_assoc] using hv
    refine ⟨fun v => if v ∈ P then 0 else if v ∈ Q then 1 else 2, ?_, ?_, ?_⟩
    · intro v _
      dsimp only
      split_ifs <;> omega
    · intro a ha b hb hab
      dsimp only
      intro e
      rcases mem a ha with a1 | a1 | a1 <;> rcases mem b hb with b1 | b1 | b1
      all_goals
        first
          | exact iP _ a1 _ b1 hab
          | exact iQ _ a1 _ b1 hab
          | exact iR _ a1 _ b1 hab
          | (revert e
             simp [a1, b1, nQP, nRP, nRQ])
    · intro i hi
      have c0 : cls (Y.erase z) (fun v => if v ∈ P then 0 else if v ∈ Q then 1 else 2) 0 = P := by
        ext v
        rw [mem_cls]
        constructor
        · rintro ⟨-, e⟩
          by_contra c
          rw [if_neg c] at e
          split_ifs at e <;> omega
        · exact fun c => ⟨sP c, if_pos c⟩
      have c1' : cls (Y.erase z) (fun v => if v ∈ P then 0 else if v ∈ Q then 1 else 2) 1 = Q := by
        ext v
        rw [mem_cls]
        constructor
        · rintro ⟨-, e⟩
          by_contra c
          rw [if_neg c] at e
          split_ifs at e <;> omega
        · exact fun c => ⟨sQ c, by rw [if_neg (nQP v c), if_pos c]⟩
      have c2' : cls (Y.erase z) (fun v => if v ∈ P then 0 else if v ∈ Q then 1 else 2) 2 = R := by
        ext v
        rw [mem_cls]
        constructor
        · rintro ⟨v0, e⟩
          rcases mem v v0 with a | a | a
          · rw [if_pos a] at e; omega
          · rw [if_neg (nQP v a), if_pos a] at e; omega
          · exact a
        · exact fun c => ⟨sR c, by rw [if_neg (nRP v c), if_neg (nRQ v c)]⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [c0, c1]
      · rw [c1', c2]
      · rw [c2', c3]
  have mk : ∀ n1 n2, n1 < 3 → n2 < 3 → n1 ≠ n0 → n2 ≠ n0 → n1 ≠ n2 →
      St F Y k (cls Y d n0) (cls Y d n1) (cls Y d n2) := by
    intro n1 n2 h1 h2 e1 e2 e12
    have ind : ∀ n, Ind F (cls Y d n) := fun n a ha b hb c =>
      hd.prop a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 c ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)
    have dis : ∀ a b, a ≠ b → Disjoint (cls Y d a) (cls Y d b) := fun a b e =>
      disjoint_left.2 fun v ha hb => e ((mem_cls.1 ha).2.symm.trans (mem_cls.1 hb).2)
    exact ⟨ind _, ind _, ind _, filter_subset _ _, filter_subset _ _, filter_subset _ _,
      dis _ _ e1.symm, dis _ _ e2.symm, dis _ _ e12, by rw [hd.card n0 n03, if_pos rfl],
      by rw [hd.card n1 h1, if_neg e1, add_zero], by rw [hd.card n2 h2, if_neg e2, add_zero]⟩
  obtain ⟨A, V, W, st⟩ : ∃ A V W, St F Y k A V W := by
    rcases (show n0 = 0 ∨ n0 = 1 ∨ n0 = 2 by omega) with e | e | e
    · exact ⟨_, _, _, mk 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact ⟨_, _, _, mk 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact ⟨_, _, _, mk 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  -- a class meets `Z`, and we take one of maximal weight
  set good := (Y.powerset).filter (fun V' => (V' ∩ Z).Nonempty ∧ ∃ A' W', St F Y k A' V' W')
    with hgood
  have ne : good.Nonempty := by
    obtain ⟨z, hz⟩ := hZne
    have zY := hZ hz
    have : z ∈ A ∪ V ∪ W := (st.cover cY).symm ▸ zY
    simp only [mem_union] at this
    rcases this with (c | c) | c
    · exact absurd c (cx.notA st hz)
    · exact ⟨V, mem_filter.2 ⟨mem_powerset.2 st.sV, ⟨z, mem_inter.2 ⟨c, hz⟩⟩, _, _, st⟩⟩
    · exact ⟨W, mem_filter.2 ⟨mem_powerset.2 st.sW, ⟨z, mem_inter.2 ⟨c, hz⟩⟩, _, _, st.swap⟩⟩
  obtain ⟨V0, hV0, hmax⟩ := exists_max_image good (wt4 x2 x3 x4) ne
  obtain ⟨-, meets, A0, W0, st0⟩ := mem_filter.1 hV0
  exact cx.final hk IH st0 meets fun A' V' W' s' m =>
    hmax V' (mem_filter.2 ⟨mem_powerset.2 s'.sV, m, A', W', s'⟩)

end CliqueFactors

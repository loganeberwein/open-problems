import CliqueFactors.Two.State

/-!
# Two deficient vertices, part 3: facts about a rooted colouring, and the moves
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W : Finset α} {c : α → ℕ} {m k r p : ℕ}

/-- number of neighbours of `y` in class `j` -/
noncomputable def nb (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (y : α) (j : ℕ) : ℕ :=
  ((cls W c j).filter (F.Adj y)).card

theorem nb_pos {y : α} {j : ℕ} (h : ∃ w ∈ cls W c j, F.Adj y w) : 1 ≤ nb F W c y j := by
  obtain ⟨w, hw, h⟩ := h
  exact card_pos.2 ⟨w, mem_filter.2 ⟨hw, h⟩⟩

section
variable (h : Big F W m k r p c) (hno : ¬ ∃ c, Equit F W m k c)
include h hno

theorem Big.p_notMem : p ∉ Acc F W c m r := fun hp => hno (h.finish (mem_filter.1 hp).2)

theorem Big.card_acc {j : ℕ} (hj : j ∈ Acc F W c m r) :
    (cls W c j).card + (if j = r then 1 else 0) = k := by
  have := h.card j (mem_range.1 (acc_subset hj))
  rwa [if_neg (fun e : j = p => h.p_notMem hno (e ▸ hj)), add_zero] at this

theorem Big.card_acc' {j : ℕ} (hj : j ∈ Acc F W c m r) (hjr : j ≠ r) : (cls W c j).card = k := by
  have := h.card_acc hno hj
  rwa [if_neg hjr, add_zero] at this

omit hno in
theorem Big.root_mem : r ∈ Acc F W c m r := (acc_conn h.rm h.lt).1

theorem Big.card_bk : ∃ q, 1 ≤ q ∧ q + (Acc F W c m r).card = m ∧
    (Bk W c (Acc F W c m r)).card = q * k + 1 := by
  set A := Acc F W c m r with hA
  have hpA : p ∉ A := h.p_notMem hno
  have hAm : A ⊆ range m := acc_subset
  have hrA : r ∈ A := h.root_mem
  have h1 := card_le_card hAm
  have h2 : (insert p A).card ≤ (range m).card :=
    card_le_card (insert_subset (mem_range.2 h.pm) hAm)
  rw [card_insert_of_notMem hpA] at h2
  rw [card_range] at h1 h2
  refine ⟨m - A.card, by omega, by omega, ?_⟩
  have e1 : (Bk W c A).card = ∑ j ∈ range m \ A, (cls (Bk W c A) c j).card :=
    card_eq_sum_card_fiberwise (f := c) fun v hv => by
      obtain ⟨h1, h2⟩ := mem_bk.1 (mem_coe.1 hv)
      exact mem_coe.2 (mem_sdiff.2 ⟨mem_range.2 (h.lt v h1), h2⟩)
  have e2 : ∀ j ∈ range m \ A, (cls (Bk W c A) c j).card = k + if j = p then 1 else 0 := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    have : cls (Bk W c A) c j = cls W c j := by
      ext v
      rw [mem_cls, mem_cls, mem_bk]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ h2⟩, h.2⟩⟩
    have h3 := h.card j (mem_range.1 h1)
    rwa [if_neg (fun e : j = r => h2 (e ▸ hrA)), add_zero, ← this] at h3
  rw [e1, sum_congr rfl e2, sum_add_distrib, sum_const, sum_ite_eq' _ p,
    if_pos (mem_sdiff.2 ⟨mem_range.2 h.pm, hpA⟩), card_sdiff_of_subset hAm, card_range,
    smul_eq_mul]

omit hno in
theorem Big.nb_bk {y : α} (hy : y ∈ Bk W c (Acc F W c m r)) {j : ℕ} (hj : j ∈ Acc F W c m r) :
    ∃ w ∈ cls W c j, F.Adj y w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := mem_bk.1 hy
  exact h2 (acc_closed h.lt hj
    (arc_iff.2 ⟨fun e => h2 (e ▸ hj), y, mem_cls.2 ⟨h1, rfl⟩, hcon⟩))

omit hno in
theorem Big.split (y : α) : deg F W y =
    ∑ j ∈ Acc F W c m r, nb F W c y j + deg F (Bk W c (Acc F W c m r)) y := by
  set A := Acc F W c m r with hA
  have hAm : A ⊆ range m := acc_subset
  have h1 : deg F W y = ∑ j ∈ range m, nb F W c y j := deg_eq_sum h.lt y
  have h2 : deg F (Bk W c A) y = ∑ j ∈ range m \ A, nb F W c y j := by
    rw [deg_eq_sum (c := c) (m := m) (fun v hv => h.lt v (mem_bk.1 hv).1) y, ← sum_sdiff hAm,
      sum_eq_zero (s := A), add_zero]
    · refine sum_congr rfl fun j hj => ?_
      unfold nb
      congr 2
      ext v
      rw [mem_cls, mem_cls, mem_bk]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ (mem_sdiff.1 hj).2⟩, h.2⟩⟩
    · intro j hj
      rw [card_eq_zero, filter_eq_empty_iff]
      intro v hv
      obtain ⟨hvB, hcv⟩ := mem_cls.1 hv
      exact absurd (hcv ▸ hj) (mem_bk.1 hvB).2
  rw [h1, h2, add_comm, sum_sdiff hAm]

omit hno in
/-- a vertex with a neighbour in each class of `P` -/
theorem Big.lower {P : Finset ℕ} (hP : P ⊆ Acc F W c m r) {y : α}
    (hnb : ∀ j ∈ P, ∃ w ∈ cls W c j, F.Adj y w) :
    P.card + deg F (Bk W c (Acc F W c m r)) y ≤ deg F W y := by
  rw [h.split y]
  refine Nat.add_le_add_right ?_ _
  rw [card_eq_sum_ones]
  exact (sum_le_sum fun j hj => nb_pos (hnb j hj)).trans (sum_le_sum_of_subset hP)

omit hno in
theorem Big.mem_iff (v : α) :
    v ∈ W ↔ v ∈ Bk W c (Acc F W c m r) ∨ ∃ j ∈ Acc F W c m r, v ∈ cls W c j := by
  constructor
  · intro hv
    by_cases hA : c v ∈ Acc F W c m r
    · exact Or.inr ⟨c v, hA, mem_cls.2 ⟨hv, rfl⟩⟩
    · exact Or.inl (mem_bk.2 ⟨hv, hA⟩)
  · rintro (hv | ⟨j, _, hv⟩)
    · exact (mem_bk.1 hv).1
    · exact (mem_cls.1 hv).1

omit hno in
theorem Big.indep {j : ℕ} : ∀ a ∈ cls W c j, ∀ b ∈ cls W c j, ¬ F.Adj a b := fun a ha b hb hab =>
  h.prop a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 hab ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)

/-- **Move A.** Swap `y` (outside the accessible part) with its only neighbour `z` in class `i`, and
put `z` into class `X`. -/
theorem Big.swapA {q i X : ℕ} (hq : q + (Acc F W c m r).card = m) {y z : α} {d : α → ℕ}
    (hy : y ∈ Bk W c (Acc F W c m r))
    (hd : Equit F ((Bk W c (Acc F W c m r)).erase y) q k d) (hi : i ∈ Acc F W c m r)
    (hz : z ∈ cls W c i) (huniq : ∀ w ∈ cls W c i, F.Adj y w → w = z)
    (hX : X ∈ Acc F W c m r) (hXi : X ≠ i) (hzX : ∀ w ∈ cls W c X, ¬ F.Adj z w) :
    ∃ c', Big F W m k r X c' ∧ cls W c' i = insert y ((cls W c i).erase z) ∧
      cls W c' X = insert z (cls W c X) ∧
      ∀ j ∈ Acc F W c m r, j ≠ i → j ≠ X → cls W c' j = cls W c j := by
  set A := Acc F W c m r with hA
  set I : ℕ → Finset α := fun j => if j = i then insert y ((cls W c i).erase z) else
    if j = X then insert z (cls W c X) else cls W c j with hI
  have Ii : I i = insert y ((cls W c i).erase z) := if_pos rfl
  have IX : I X = insert z (cls W c X) := by simp only [hI, if_neg hXi, if_pos rfl, if_true]
  have Io : ∀ j, j ≠ i → j ≠ X → I j = cls W c j := fun j h1 h2 => by
    simp only [hI, if_neg h1, if_neg h2]
  have yA : ∀ j ∈ A, y ∉ cls W c j := fun j hj hyj =>
    (mem_bk.1 hy).2 ((mem_cls.1 hyj).2 ▸ hj)
  have hzy : z ≠ y := fun e => yA i hi (e ▸ hz)
  have zcls : ∀ j, z ∈ cls W c j → j = i := fun j hj =>
    (mem_cls.1 hj).2.symm.trans (mem_cls.1 hz).2
  have Bcls : ∀ j ∈ A, ∀ v ∈ cls W c j, v ∉ Bk W c A := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  -- where the vertices of the new classes come from
  have memI : ∀ j v, v ∈ I j ↔ (v = y ∧ j = i) ∨ (v = z ∧ j = X) ∨ (v ≠ z ∧ v ∈ cls W c j) := by
    intro j v
    by_cases hji : j = i
    · subst hji
      rw [Ii, mem_insert, mem_erase]
      simp [hXi.symm]
    · by_cases hjX : j = X
      · subst hjX
        rw [IX, mem_insert]
        have : z ∉ cls W c j := fun h => hji (zcls j h)
        constructor
        · rintro (h | h)
          · exact Or.inr (Or.inl ⟨h, rfl⟩)
          · exact Or.inr (Or.inr ⟨fun e => this (e ▸ h), h⟩)
        · rintro (h | h | h)
          · exact absurd h.2 hji
          · exact Or.inl h.1
          · exact Or.inr h.2
      · rw [Io j hji hjX]
        have : z ∉ cls W c j := fun h => hji (zcls j h)
        constructor
        · exact fun h => Or.inr (Or.inr ⟨fun e => this (e ▸ h), h⟩)
        · rintro (h | h | h)
          · exact absurd h.2 hji
          · exact absurd h.2 hjX
          · exact h.2
  obtain ⟨c', h1, h2, _⟩ := change_in (F := F) (W := W) (k := k) (r := r) (J := A) (q := q)
    (p' := X) (Y := (Bk W c A).erase y) (I := I) (d := d) h.rm h.root_mem acc_subset hq
    (by
      intro v
      rw [h.mem_iff v, mem_erase]
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact Or.inl h.2
        · rcases (memI j v).1 h with h | h | h
          · exact Or.inl (h.1 ▸ hy)
          · exact Or.inr ⟨i, hi, h.1 ▸ hz⟩
          · exact Or.inr ⟨j, hj, h.2⟩
      · rintro (h | ⟨j, hj, h⟩)
        · by_cases hvy : v = y
          · exact Or.inr ⟨i, hi, (memI i v).2 (Or.inl ⟨hvy, rfl⟩)⟩
          · exact Or.inl ⟨hvy, h⟩
        · by_cases hvz : v = z
          · exact Or.inr ⟨X, hX, (memI X v).2 (Or.inr (Or.inl ⟨hvz, rfl⟩))⟩
          · exact Or.inr ⟨j, hj, (memI j v).2 (Or.inr (Or.inr ⟨hvz, h⟩))⟩)
    (by
      intro j hj v hv hvY
      obtain ⟨hvy, hvB⟩ := mem_erase.1 hvY
      rcases (memI j v).1 hv with h | h | h
      · exact hvy h.1
      · exact Bcls i hi z hz (h.1 ▸ hvB)
      · exact Bcls j hj v h.2 hvB)
    (by
      intro a ha b hb v hva hvb
      rcases (memI a v).1 hva with h1 | h1 | h1 <;> rcases (memI b v).1 hvb with h2 | h2 | h2
      · exact h1.2.trans h2.2.symm
      · exact absurd (h2.1.symm.trans h1.1) hzy
      · exact absurd (h1.1 ▸ h2.2) (yA b hb)
      · exact absurd (h1.1.symm.trans h2.1) hzy
      · exact h1.2.trans h2.2.symm
      · exact absurd h1.1 h2.1
      · exact absurd (h2.1 ▸ h1.2) (yA a ha)
      · exact absurd h2.1 h1.1
      · exact (mem_cls.1 h1.2).2.symm.trans (mem_cls.1 h2.2).2)
    (by
      intro j hj a ha b hb hab
      have yy : ∀ b, (b ≠ z ∧ b ∈ cls W c i) → ¬ F.Adj y b := fun b hb h => hb.1 (huniq b hb.2 h)
      rcases (memI j a).1 ha with h1 | h1 | h1 <;> rcases (memI j b).1 hb with h2 | h2 | h2
      · exact hab.ne (h1.1.trans h2.1.symm)
      · exact hXi (h2.2.symm.trans h1.2)
      · exact yy b ⟨h2.1, h1.2 ▸ h2.2⟩ (h1.1 ▸ hab)
      · exact hXi (h1.2.symm.trans h2.2)
      · exact hab.ne (h1.1.trans h2.1.symm)
      · exact hzX b (h1.2 ▸ h2.2) (h1.1 ▸ hab)
      · exact yy a ⟨h1.1, h2.2 ▸ h1.2⟩ (h2.1 ▸ hab.symm)
      · exact hzX a (h2.2 ▸ h1.2) (h2.1 ▸ hab.symm)
      · exact h.indep a h1.2 b h2.2 hab)
    hX
    (by
      intro j hj
      have h0 := h.card_acc hno hj
      by_cases hji : j = i
      · subst hji
        rw [Ii, card_insert_of_notMem (fun h => yA j hj (mem_of_mem_erase h)),
          card_erase_add_one hz, if_neg hXi.symm]
        omega
      · by_cases hjX : j = X
        · subst hjX
          rw [IX, card_insert_of_notMem (fun h => hji (zcls j h)), if_pos (rfl : j = j)]
          omega
        · rw [Io j hji hjX, if_neg hjX]
          omega)
    hd
  exact ⟨c', h1, by rw [h2 i hi, Ii], by rw [h2 X hX, IX], fun j hj hji hjX => by
    rw [h2 j hj, Io j hji hjX]⟩

/-- the first lemma on solo vertices: if `z` is the only neighbour of `y` in class `i`, then `z` has
a neighbour in every class that reaches the root without class `i` -/
theorem Big.solo_nb {q i X : ℕ} {P : Finset ℕ} (hP : Conn (Arc F W c) r P)
    (hPA : P ⊆ Acc F W c m r) (hiP : i ∉ P)
    (hq : q + (Acc F W c m r).card = m) {y z : α}
    (hy : y ∈ Bk W c (Acc F W c m r))
    (hd : ∃ d, Equit F ((Bk W c (Acc F W c m r)).erase y) q k d) (hi : i ∈ Acc F W c m r)
    (hz : z ∈ cls W c i) (huniq : ∀ w ∈ cls W c i, F.Adj y w → w = z)
    (hX : X ∈ P) : ∃ w ∈ cls W c X, F.Adj z w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ := hd
  obtain ⟨c', h1, h2, h3, h4⟩ := h.swapA hno hq hy hd hi hz huniq (hPA hX)
    (fun e => hiP (e ▸ hX)) hcon
  refine hno (h1.finish (reach_grow hP hX (fun j hj hjX =>
    h4 j (hPA hj) (fun e => hiP (e ▸ hj)) hjX) ?_))
  rw [h3]; exact subset_insert _ _

omit hno in
/-- **Move B/C, common part.** Replace class `i` by `I0`, recolour the rest `Y`. -/
theorem Big.replace_aux {i : ℕ} {I0 Y : Finset α} (hi : i ∈ Acc F W c m r)
    (hpart : ∀ v, (v ∈ I0 ∨ v ∈ Y) ↔ (v ∈ cls W c i ∨ v ∈ Bk W c (Acc F W c m r)))
    (hdisj : ∀ v ∈ I0, v ∉ Y) (hI0 : ∀ a ∈ I0, ∀ b ∈ I0, ¬ F.Adj a b) :
    let I : ℕ → Finset α := fun j => if j = i then I0 else cls W c j
    (∀ v, (v ∈ Y ∨ ∃ j ∈ Acc F W c m r, v ∈ I j) ↔ v ∈ W) ∧
    (∀ j ∈ Acc F W c m r, ∀ v ∈ I j, v ∉ Y) ∧
    (∀ i ∈ Acc F W c m r, ∀ j ∈ Acc F W c m r, ∀ v, v ∈ I i → v ∈ I j → i = j) ∧
    (∀ j ∈ Acc F W c m r, ∀ a ∈ I j, ∀ b ∈ I j, ¬ F.Adj a b) := by
  intro I
  set A := Acc F W c m r with hA
  have Ii : I i = I0 := if_pos rfl
  have Io : ∀ j, j ≠ i → I j = cls W c j := fun j h1 => if_neg h1
  have Bcls : ∀ j ∈ A, ∀ v ∈ cls W c j, v ∉ Bk W c A := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  have key : ∀ j ∈ A, j ≠ i → ∀ v ∈ cls W c j, v ∉ I0 ∧ v ∉ Y := by
    intro j hj hji v hv
    rw [← not_or, hpart v, not_or]
    exact ⟨fun h => hji ((mem_cls.1 hv).2.symm.trans (mem_cls.1 h).2), Bcls j hj v hv⟩
  refine ⟨fun v => ?_, fun j hj v hv => ?_, fun a ha b hb v hva hvb => ?_, fun j hj => ?_⟩
  · rw [h.mem_iff v]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · rcases (hpart v).1 (Or.inr h) with h | h
        · exact Or.inr ⟨i, hi, h⟩
        · exact Or.inl h
      · by_cases hji : j = i
        · rw [hji, Ii] at h
          rcases (hpart v).1 (Or.inl h) with h | h
          · exact Or.inr ⟨i, hi, h⟩
          · exact Or.inl h
        · exact Or.inr ⟨j, hj, Io j hji ▸ h⟩
    · have back : (v ∈ cls W c i ∨ v ∈ Bk W c A) → v ∈ Y ∨ ∃ j ∈ A, v ∈ I j := fun h => by
        rcases (hpart v).2 h with h | h
        · exact Or.inr ⟨i, hi, by rw [Ii]; exact h⟩
        · exact Or.inl h
      rintro (h | ⟨j, hj, h⟩)
      · exact back (Or.inr h)
      · by_cases hji : j = i
        · exact back (Or.inl (hji ▸ h))
        · exact Or.inr ⟨j, hj, by rw [Io j hji]; exact h⟩
  · by_cases hji : j = i
    · rw [hji, Ii] at hv; exact hdisj v hv
    · rw [Io j hji] at hv; exact (key j hj hji v hv).2
  · by_cases hai : a = i <;> by_cases hbi : b = i
    · rw [hai, hbi]
    · rw [hai, Ii] at hva; rw [Io b hbi] at hvb
      exact absurd hva (key b hb hbi v hvb).1
    · rw [hbi, Ii] at hvb; rw [Io a hai] at hva
      exact absurd hvb (key a ha hai v hva).1
    · rw [Io a hai] at hva; rw [Io b hbi] at hvb
      exact (mem_cls.1 hva).2.symm.trans (mem_cls.1 hvb).2
  · by_cases hji : j = i
    · rw [hji, Ii]; exact hI0
    · rw [Io j hji]; exact h.indep

/-- **Move B.** Replace class `i` by `I0` of the same size -/
theorem Big.replace {q i n0 : ℕ} {I0 Y : Finset α} {d : α → ℕ}
    (hq : q + (Acc F W c m r).card = m) (hi : i ∈ Acc F W c m r) (hir : i ≠ r)
    (hpart : ∀ v, (v ∈ I0 ∨ v ∈ Y) ↔ (v ∈ cls W c i ∨ v ∈ Bk W c (Acc F W c m r)))
    (hdisj : ∀ v ∈ I0, v ∉ Y) (hI0 : ∀ a ∈ I0, ∀ b ∈ I0, ¬ F.Adj a b) (hk : I0.card = k)
    (hd : Over F Y q k n0 d) :
    ∃ c' p', p' ∉ Acc F W c m r ∧ Big F W m k r p' c' ∧ cls W c' i = I0 ∧
      (∀ j ∈ Acc F W c m r, j ≠ i → cls W c' j = cls W c j) ∧
      (∀ v ∈ Y, c' v ∉ Acc F W c m r) ∧ ∀ v ∈ Y, d v = n0 → c' v = p' := by
  obtain ⟨a1, a2, a3, a4⟩ := h.replace_aux hi hpart hdisj hI0
  obtain ⟨c', p', h1, h2, h3, h4, h5⟩ := change_out (k := k) h.rm h.root_mem acc_subset hq a1 a2 a3 a4
    (by
      intro j hj
      by_cases hji : j = i
      · rw [hji, if_pos (rfl : i = i), if_neg hir, hk, add_zero]
      · rw [if_neg hji]; exact h.card_acc hno hj) hd
  exact ⟨c', p', h1, h2, by rw [h3 i hi, if_pos rfl], fun j hj hji => by
    rw [h3 j hj, if_neg hji], h4, h5⟩

/-- **Move C.** Replace class `i` by `I0` of size `k + 1` -/
theorem Big.replace' {q i : ℕ} {I0 Y : Finset α} {d : α → ℕ}
    (hq : q + (Acc F W c m r).card = m) (hi : i ∈ Acc F W c m r) (hir : i ≠ r)
    (hpart : ∀ v, (v ∈ I0 ∨ v ∈ Y) ↔ (v ∈ cls W c i ∨ v ∈ Bk W c (Acc F W c m r)))
    (hdisj : ∀ v ∈ I0, v ∉ Y) (hI0 : ∀ a ∈ I0, ∀ b ∈ I0, ¬ F.Adj a b) (hk : I0.card = k + 1)
    (hd : Equit F Y q k d) :
    ∃ c', Big F W m k r i c' ∧ cls W c' i = I0 ∧
      (∀ j ∈ Acc F W c m r, j ≠ i → cls W c' j = cls W c j) := by
  obtain ⟨a1, a2, a3, a4⟩ := h.replace_aux hi hpart hdisj hI0
  obtain ⟨c', h2, h3, h4⟩ := change_in (k := k) h.rm h.root_mem acc_subset hq a1 a2 a3 a4 hi
    (by
      intro j hj
      by_cases hji : j = i
      · rw [hji, if_pos (rfl : i = i), if_neg hir, if_pos (rfl : i = i), hk]
      · rw [if_neg hji, if_neg hji]; exact h.card_acc hno hj) hd
  exact ⟨c', h2, by rw [h3 i hi, if_pos rfl], fun j hj hji => by
    rw [h3 j hj, if_neg hji]⟩

/-- Move C fills the root if the new class still reaches it -/
theorem Big.replace_finish {q i X : ℕ} {P : Finset ℕ} {I0 Y : Finset α} {d : α → ℕ} {v : α}
    (hq : q + (Acc F W c m r).card = m) (hi : i ∈ Acc F W c m r) (hir : i ≠ r)
    (hpart : ∀ v, (v ∈ I0 ∨ v ∈ Y) ↔ (v ∈ cls W c i ∨ v ∈ Bk W c (Acc F W c m r)))
    (hdisj : ∀ v ∈ I0, v ∉ Y) (hI0 : ∀ a ∈ I0, ∀ b ∈ I0, ¬ F.Adj a b) (hk : I0.card = k + 1)
    (hd : Equit F Y q k d) (hP : Conn (Arc F W c) r P) (hPA : P ⊆ Acc F W c m r) (hiP : i ∉ P)
    (hX : X ∈ P) (hv : v ∈ I0) (hvX : ∀ w ∈ cls W c X, ¬ F.Adj v w) : False := by
  obtain ⟨c', h1, h2, h3⟩ := h.replace' hno hq hi hir hpart hdisj hI0 hk hd
  have same : ∀ j ∈ P, cls W c' j = cls W c j := fun j hj =>
    h3 j (hPA hj) (fun e => hiP (e ▸ hj))
  have := conn_insert (hP.congr_cls same) hX
    (arc_iff.2 ⟨fun e : i = X => hiP (e ▸ hX), v, h2 ▸ hv, by rw [same X hX]; exact hvX⟩)
  exact hno (h1.finish (rtg_mono (fun _ _ h => h.1) (this.2 i (mem_insert_self _ _))))

omit h hno in
/-- after move B, if class `i` still reaches the root and some `y2 ∈ Y` has no neighbour in it, the
accessible part contains `P`, `i` and one more class -/
theorem replace_gain {i X p' : ℕ} {P : Finset ℕ} {I0 Y : Finset α} {c' : α → ℕ} {v y2 : α}
    (hi : i ∈ Acc F W c m r) (hYW : Y ⊆ W)
    (h2 : Big F W m k r p' c') (h3 : cls W c' i = I0)
    (h4 : ∀ j ∈ Acc F W c m r, j ≠ i → cls W c' j = cls W c j)
    (h5 : ∀ v ∈ Y, c' v ∉ Acc F W c m r)
    (hP : Conn (Arc F W c) r P) (hPA : P ⊆ Acc F W c m r) (hiP : i ∉ P)
    (hX : X ∈ P) (hv : v ∈ I0) (hvX : ∀ w ∈ cls W c X, ¬ F.Adj v w)
    (hy2 : y2 ∈ Y) (hy2I : ∀ w ∈ I0, ¬ F.Adj y2 w) :
    insert (c' y2) (insert i P) ⊆ Acc F W c' m r ∧ P.card + 2 ≤ (Acc F W c' m r).card := by
  have same : ∀ j ∈ P, cls W c' j = cls W c j := fun j hj =>
    h4 j (hPA hj) (fun e => hiP (e ▸ hj))
  have g1 := conn_insert (hP.congr_cls same) hX
    (arc_iff.2 ⟨fun e : i = X => hiP (e ▸ hX), v, h3 ▸ hv, by rw [same X hX]; exact hvX⟩)
  have hy2A := h5 y2 hy2
  have hne : c' y2 ≠ i := fun e => hy2A (e ▸ hi)
  have g2 := conn_insert g1 (mem_insert_self i P) (i := c' y2)
    (arc_iff.2 ⟨hne, y2, mem_cls.2 ⟨hYW hy2, rfl⟩, by rw [h3]; exact hy2I⟩)
  have sub : insert (c' y2) (insert i P) ⊆ Acc F W c' m r := by
    refine conn_subset_acc (fun j hj => ?_) g2
    rcases mem_insert.1 hj with rfl | hj
    · exact mem_range.2 (h2.lt y2 (hYW hy2))
    rcases mem_insert.1 hj with rfl | hj
    · exact acc_subset hi
    · exact acc_subset (hPA hj)
  refine ⟨sub, ?_⟩
  have := card_le_card sub
  rwa [card_insert_of_notMem, card_insert_of_notMem hiP] at this
  rw [mem_insert, not_or]
  exact ⟨hne, fun h => hy2A (hPA h)⟩

end

end CliqueFactors

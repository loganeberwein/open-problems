import CliqueFactors.Two.State
import Mathlib.Combinatorics.Hall.Basic

/-!
# Three deficient vertices: the rooted setting

Section 0, exchange 1.1 and Lemma K of `notes/T3-ALL-M-PROOF.md`.

Notation here: `m` is the number of colour classes (the `m - 1` of the file) and `k` their size
(the `r` of the file). A state colours `Y` with `m` classes of size `k`, except class `x0`, which
has size `k + 1`. The index `m` stands for the root: class `i` has an arc to it when it contains a
vertex of `Z`.
-/

namespace CliqueFactors.Three

open Finset Relation CliqueFactors
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {c : α → ℕ} {m k x0 : ℕ}

/-- a state -/
structure Rt (F : SimpleGraph α) (Y : Finset α) (m k x0 : ℕ) (c : α → ℕ) : Prop where
  lt : ∀ v ∈ Y, c v < m
  prop : Proper F Y c
  hx0 : x0 < m
  card : ∀ i < m, (cls Y c i).card = k + (if i = x0 then 1 else 0)

/-- the conclusion of the rooted statement -/
def Finish (F : SimpleGraph α) (Y Z : Finset α) (m k : ℕ) : Prop :=
  ∃ z ∈ Z, ∃ c, Equit F (Y.erase z) m k c

/-- the arcs, including those to the root `m` -/
def Rf (F : SimpleGraph α) (Y Z : Finset α) (c : α → ℕ) (m i j : ℕ) : Prop :=
  i < m ∧ ((j = m ∧ ∃ z ∈ cls Y c i, z ∈ Z) ∨ (j < m ∧ Arc F Y c i j))

/-- the accessible classes (without the root) -/
noncomputable def Ac (F : SimpleGraph α) (Y Z : Finset α) (c : α → ℕ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun i => ReflTransGen (Rf F Y Z c m) i m

theorem mem_ac {i : ℕ} : i ∈ Ac F Y Z c m ↔ i < m ∧ ReflTransGen (Rf F Y Z c m) i m := by
  rw [Ac, mem_filter, mem_range]

theorem ac_subset : Ac F Y Z c m ⊆ range m := filter_subset _ _

theorem ac_closed {i j : ℕ} (hj : j ∈ Ac F Y Z c m) (h : Arc F Y c i j)
    (hi : i < m) : i ∈ Ac F Y Z c m :=
  mem_ac.2 ⟨hi, (mem_ac.1 hj).2.head ⟨hi, Or.inr ⟨(mem_ac.1 hj).1, h⟩⟩⟩

/-- a path to the root ends at a class with a vertex of `Z`; it survives removing that vertex -/
theorem last_class {i : ℕ} (h : ReflTransGen (Rf F Y Z c m) i m) (hi : i ≠ m) :
    ∃ j z, j < m ∧ z ∈ cls Y c j ∧ z ∈ Z ∧ ReflTransGen (Arc F (Y.erase z) c) i j := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hi
  | @head a b hab _ ih =>
    obtain ⟨ha, hab⟩ := hab
    rcases hab with ⟨_, z, hz, hzZ⟩ | ⟨hb, harc⟩
    · exact ⟨a, z, ha, hz, hzZ, .refl⟩
    obtain ⟨j, z, hj, hz, hzZ, hp⟩ := ih hb.ne
    refine ⟨j, z, hj, hz, hzZ, ?_⟩
    by_cases haj : a = j
    · rw [haj]
    refine hp.head ?_
    obtain ⟨hne, u, hu, hcu, hmov⟩ := harc
    have huz : u ≠ z := fun e => haj (hcu ▸ e ▸ (mem_cls.1 hz).2)
    exact ⟨hne, u, mem_erase.2 ⟨huz, hu⟩, hcu, fun w hw => hmov w (mem_of_mem_erase hw)⟩

/-- if the big class is accessible, we are done -/
theorem Rt.finish (h : Rt F Y m k x0 c) (hr : ReflTransGen (Rf F Y Z c m) x0 m) :
    Finish F Y Z m k := by
  obtain ⟨j, z, hj, hz, hzZ, hp⟩ := last_class hr h.hx0.ne
  obtain ⟨s, hs⟩ := RA.of_reach hp
  have hsm : ∀ t ∈ s, t < m := by
    intro t ht
    rcases ReflTransGen.cases_head (hs.reach t ht) with e | ⟨b, hb, _⟩
    · rw [e]; exact hj
    · obtain ⟨_, u, hu, hc, _⟩ := hb
      rw [← hc]; exact h.lt u (mem_of_mem_erase hu)
  obtain ⟨c', h1, h2, h3, _⟩ := shift (W := Y.erase z)
    (fun u hu v hv => h.prop u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
    (fun v hv => h.lt v (mem_of_mem_erase hv)) hs hsm
  refine ⟨z, hzZ, c', h2, h1, fun t ht => ?_⟩
  have e1 : cls (Y.erase z) c t = (cls Y c t).erase z := by
    ext v
    simp only [mem_cls, mem_erase]
    tauto
  have e2 : ((cls Y c t).erase z).card + (if t = j then 1 else 0) = (cls Y c t).card := by
    by_cases htj : t = j
    · rw [if_pos htj, htj, card_erase_add_one hz]
    · have : z ∉ cls Y c t := fun hzt => htj ((mem_cls.1 hzt).2.symm.trans (mem_cls.1 hz).2)
      rw [if_neg htj, erase_eq_of_notMem this, add_zero]
  have := h3 t
  rw [e1] at this
  have := h.card t ht
  omega

/-! ### The inaccessible part -/

section
variable (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k)
include h hno

theorem Rt.x0_notMem : x0 ∉ Ac F Y Z c m := fun hx => hno (h.finish (mem_ac.1 hx).2)

theorem Rt.card_ac {j : ℕ} (hj : j ∈ Ac F Y Z c m) : (cls Y c j).card = k := by
  have := h.card j (mem_ac.1 hj).1
  rwa [if_neg (fun e : j = x0 => h.x0_notMem hno (e ▸ hj)), add_zero] at this

theorem Rt.card_bk : ∃ q, 1 ≤ q ∧ q + (Ac F Y Z c m).card = m ∧
    (Bk Y c (Ac F Y Z c m)).card = q * k + 1 := by
  set A := Ac F Y Z c m with hA
  have hpA : x0 ∉ A := h.x0_notMem hno
  have hAm : A ⊆ range m := ac_subset
  have h1 := card_le_card hAm
  have h2 : (insert x0 A).card ≤ (range m).card :=
    card_le_card (insert_subset (mem_range.2 h.hx0) hAm)
  rw [card_insert_of_notMem hpA] at h2
  rw [card_range] at h1 h2
  refine ⟨m - A.card, by omega, by omega, ?_⟩
  have e1 : (Bk Y c A).card = ∑ j ∈ range m \ A, (cls (Bk Y c A) c j).card :=
    card_eq_sum_card_fiberwise (f := c) fun v hv => by
      obtain ⟨h1, h2⟩ := mem_bk.1 (mem_coe.1 hv)
      exact mem_coe.2 (mem_sdiff.2 ⟨mem_range.2 (h.lt v h1), h2⟩)
  have e2 : ∀ j ∈ range m \ A, (cls (Bk Y c A) c j).card = k + if j = x0 then 1 else 0 := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    have : cls (Bk Y c A) c j = cls Y c j := by
      ext v
      rw [mem_cls, mem_cls, mem_bk]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ h2⟩, h.2⟩⟩
    rw [this]
    exact h.card j (mem_range.1 h1)
  rw [e1, sum_congr rfl e2, sum_add_distrib, sum_const, sum_ite_eq' _ x0,
    if_pos (mem_sdiff.2 ⟨mem_range.2 h.hx0, hpA⟩), card_sdiff_of_subset hAm, card_range,
    smul_eq_mul]

omit hno in
theorem Rt.bk_notZ {y : α} (hy : y ∈ Bk Y c (Ac F Y Z c m)) : y ∉ Z := by
  intro hz
  obtain ⟨h1, h2⟩ := mem_bk.1 hy
  exact h2 (mem_ac.2 ⟨h.lt y h1, .single ⟨h.lt y h1, Or.inl ⟨rfl, y, mem_cls.2 ⟨h1, rfl⟩, hz⟩⟩⟩)

omit hno in
/-- every vertex outside the accessible classes has a neighbour in each of them -/
theorem Rt.hits {y : α} (hy : y ∈ Bk Y c (Ac F Y Z c m)) {j : ℕ} (hj : j ∈ Ac F Y Z c m) :
    ∃ w ∈ cls Y c j, F.Adj y w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := mem_bk.1 hy
  exact h2 (ac_closed hj
    (arc_iff.2 ⟨fun e => h2 (e ▸ hj), y, mem_cls.2 ⟨h1, rfl⟩, hcon⟩) (h.lt y h1))

end

/-! ### Exchange 1.1 -/

/-- the arcs that avoid the class `i` -/
def Rav (F : SimpleGraph α) (Y Z : Finset α) (c : α → ℕ) (m i a b : ℕ) : Prop :=
  Rf F Y Z c m a b ∧ a ≠ i ∧ b ≠ i

/-- **1.1.** Let `z` be the only neighbour of `y` in the accessible class `i`, where `y` is outside
the accessible part and the rest of that part can be coloured. If `X` reaches the root avoiding `i`
and `z` misses `X` (for the root: `z ∈ Z`), we are done. -/
theorem Rt.exchange (h : Rt F Y m k x0 c) {q i X : ℕ} (hq : q + (Ac F Y Z c m).card = m)
    {y z : α} {d : α → ℕ} (hy : y ∈ Bk Y c (Ac F Y Z c m))
    (hd : Equit F ((Bk Y c (Ac F Y Z c m)).erase y) q k d) (hi : i ∈ Ac F Y Z c m)
    (hz : z ∈ cls Y c i) (huniq : ∀ w ∈ cls Y c i, F.Adj y w → w = z)
    (hX : ReflTransGen (Rav F Y Z c m i) X m)
    (hmiss : (X = m ∧ z ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj z w)) :
    Finish F Y Z m k := by
  by_contra hno
  set A := Ac F Y Z c m with hA
  have yA : ∀ j ∈ A, y ∉ cls Y c j := fun j hj hyj =>
    (mem_bk.1 hy).2 ((mem_cls.1 hyj).2 ▸ hj)
  have hzy : z ≠ y := fun e => yA i hi (e ▸ hz)
  have zcls : ∀ j, z ∈ cls Y c j → j = i := fun j hj =>
    (mem_cls.1 hj).2.symm.trans (mem_cls.1 hz).2
  have zY : z ∈ Y := (mem_cls.1 hz).1
  have yY : y ∈ Y := (mem_bk.1 hy).1
  have Bcls : ∀ j ∈ A, ∀ v ∈ cls Y c j, v ∉ Bk Y c A := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  have hind : ∀ j, ∀ a ∈ cls Y c j, ∀ b ∈ cls Y c j, ¬ F.Adj a b := fun j a ha b hb hab =>
    h.prop a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 hab
      ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)
  -- the class `i` with `y` in the place of `z`
  have indI : ∀ a ∈ insert y ((cls Y c i).erase z), ∀ b ∈ insert y ((cls Y c i).erase z),
      ¬ F.Adj a b := by
    intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact hab.ne (ha'.trans hb'.symm)
    · obtain ⟨h1, h2⟩ := mem_erase.1 hb'
      exact h1 (huniq b h2 (ha' ▸ hab))
    · obtain ⟨h1, h2⟩ := mem_erase.1 ha'
      exact h1 (huniq a h2 (hb' ▸ hab.symm))
    · exact hind i a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
  rcases hmiss with ⟨-, hzZ⟩ | ⟨hXm, hzX⟩
  · -- `z` may simply be removed
    set I : ℕ → Finset α := fun j => if j = i then insert y ((cls Y c i).erase z) else cls Y c j
      with hI
    have Ii : I i = insert y ((cls Y c i).erase z) := if_pos rfl
    have Io : ∀ j, j ≠ i → I j = cls Y c j := fun j hj => if_neg hj
    have memI : ∀ j v, v ∈ I j ↔ (v = y ∧ j = i) ∨ (v ≠ z ∧ v ∈ cls Y c j) := by
      intro j v
      by_cases hji : j = i
      · subst hji
        rw [Ii, mem_insert, mem_erase]
        simp
      · rw [Io j hji]
        constructor
        · exact fun hv => Or.inr ⟨fun e => hji (zcls j (e ▸ hv)), hv⟩
        · rintro (hv | hv)
          · exact absurd hv.2 hji
          · exact hv.2
    obtain ⟨c', e, h1, h2, h3, h4, _, h6, h7⟩ := rebuild (F := F) (W := Y.erase z) (m := m)
      (J := A) (q := q) (Y := (Bk Y c A).erase y) (I := I) (d := d) ac_subset hq
      (by
        intro v
        rw [mem_erase (s := Y)]
        constructor
        · rintro (hv | ⟨j, hj, hv⟩)
          · obtain ⟨_, hvB⟩ := mem_erase.1 hv
            exact ⟨fun e => h.bk_notZ hvB (e ▸ hzZ), (mem_bk.1 hvB).1⟩
          · rcases (memI j v).1 hv with hv | hv
            · exact ⟨fun e => hzy (e.symm.trans hv.1), hv.1 ▸ yY⟩
            · exact ⟨hv.1, (mem_cls.1 hv.2).1⟩
        · rintro ⟨hvz, hvY⟩
          by_cases hvy : v = y
          · exact Or.inr ⟨i, hi, (memI i v).2 (Or.inl ⟨hvy, rfl⟩)⟩
          by_cases hvA : c v ∈ A
          · exact Or.inr ⟨c v, hvA, (memI _ v).2 (Or.inr ⟨hvz, mem_cls.2 ⟨hvY, rfl⟩⟩)⟩
          · exact Or.inl (mem_erase.2 ⟨hvy, mem_bk.2 ⟨hvY, hvA⟩⟩))
      (by
        intro j hj v hv hvB
        obtain ⟨hvy, hvB⟩ := mem_erase.1 hvB
        rcases (memI j v).1 hv with hv | hv
        · exact hvy hv.1
        · exact Bcls j hj v hv.2 hvB)
      (by
        intro a ha b hb v hva hvb
        rcases (memI a v).1 hva with ha' | ha' <;> rcases (memI b v).1 hvb with hb' | hb'
        · exact ha'.2.trans hb'.2.symm
        · exact absurd (ha'.1 ▸ hb'.2) (yA b hb)
        · exact absurd (hb'.1 ▸ ha'.2) (yA a ha)
        · exact (mem_cls.1 ha'.2).2.symm.trans (mem_cls.1 hb'.2).2)
      (by
        intro j _
        by_cases hji : j = i
        · rw [hji, Ii]; exact indI
        · rw [Io j hji]; exact hind j)
      hd.2.1 hd.1
    refine hno ⟨z, hzZ, c', h3, h4, fun t ht => ?_⟩
    by_cases htA : t ∈ A
    · rw [h6 t htA]
      by_cases hti : t = i
      · rw [hti, Ii, card_insert_of_notMem (fun hm => yA i hi (mem_of_mem_erase hm)),
          card_erase_add_one hz]
        exact h.card_ac hno hi
      · rw [Io t hti]; exact h.card_ac hno htA
    · obtain ⟨n, hn, rfl⟩ := h2 t ht htA
      rw [h7 n hn]; exact hd.2.2 n hn
  · -- `z` moves to the class `X`
    have hXi : X ≠ i := by
      intro e
      rcases ReflTransGen.cases_head hX with e' | ⟨b, hb, _⟩
      · omega
      · exact hb.2.1 e
    have hXA : X ∈ A := mem_ac.2 ⟨hXm, rtg_mono (fun _ _ h => h.1) hX⟩
    set I : ℕ → Finset α := fun j => if j = i then insert y ((cls Y c i).erase z) else
      if j = X then insert z (cls Y c X) else cls Y c j with hI
    have Ii : I i = insert y ((cls Y c i).erase z) := if_pos rfl
    have IX : I X = insert z (cls Y c X) := by simp only [hI, if_neg hXi, if_true]
    have Io : ∀ j, j ≠ i → j ≠ X → I j = cls Y c j := fun j h1 h2 => by
      simp only [hI, if_neg h1, if_neg h2]
    have memI : ∀ j v, v ∈ I j ↔ (v = y ∧ j = i) ∨ (v = z ∧ j = X) ∨ (v ≠ z ∧ v ∈ cls Y c j) := by
      intro j v
      by_cases hji : j = i
      · subst hji
        rw [Ii, mem_insert, mem_erase]
        simp [hXi.symm]
      · by_cases hjX : j = X
        · subst hjX
          rw [IX, mem_insert]
          have : z ∉ cls Y c j := fun h => hji (zcls j h)
          constructor
          · rintro (h | h)
            · exact Or.inr (Or.inl ⟨h, rfl⟩)
            · exact Or.inr (Or.inr ⟨fun e => this (e ▸ h), h⟩)
          · rintro (h | h | h)
            · exact absurd h.2 hji
            · exact Or.inl h.1
            · exact Or.inr h.2
        · rw [Io j hji hjX]
          have : z ∉ cls Y c j := fun h => hji (zcls j h)
          constructor
          · exact fun h => Or.inr (Or.inr ⟨fun e => this (e ▸ h), h⟩)
          · rintro (h | h | h)
            · exact absurd h.2 hji
            · exact absurd h.2 hjX
            · exact h.2
    obtain ⟨c', e, h1, h2, h3, h4, _, h6, h7⟩ := rebuild (F := F) (W := Y) (m := m)
      (J := A) (q := q) (Y := (Bk Y c A).erase y) (I := I) (d := d) ac_subset hq
      (by
        intro v
        constructor
        · rintro (hv | ⟨j, hj, hv⟩)
          · exact (mem_bk.1 (mem_of_mem_erase hv)).1
          · rcases (memI j v).1 hv with hv | hv | hv
            · exact hv.1 ▸ yY
            · exact hv.1 ▸ zY
            · exact (mem_cls.1 hv.2).1
        · intro hvY
          by_cases hvy : v = y
          · exact Or.inr ⟨i, hi, (memI i v).2 (Or.inl ⟨hvy, rfl⟩)⟩
          by_cases hvz : v = z
          · exact Or.inr ⟨X, hXA, (memI X v).2 (Or.inr (Or.inl ⟨hvz, rfl⟩))⟩
          by_cases hvA : c v ∈ A
          · exact Or.inr ⟨c v, hvA, (memI _ v).2 (Or.inr (Or.inr ⟨hvz, mem_cls.2 ⟨hvY, rfl⟩⟩))⟩
          · exact Or.inl (mem_erase.2 ⟨hvy, mem_bk.2 ⟨hvY, hvA⟩⟩))
      (by
        intro j hj v hv hvB
        obtain ⟨hvy, hvB⟩ := mem_erase.1 hvB
        rcases (memI j v).1 hv with hv | hv | hv
        · exact hvy hv.1
        · exact Bcls i hi v (hv.1 ▸ hz) hvB
        · exact Bcls j hj v hv.2 hvB)
      (by
        intro a ha b hb v hva hvb
        rcases (memI a v).1 hva with ha' | ha' | ha' <;>
          rcases (memI b v).1 hvb with hb' | hb' | hb'
        · exact ha'.2.trans hb'.2.symm
        · exact absurd (hb'.1.symm.trans ha'.1) hzy
        · exact absurd (ha'.1 ▸ hb'.2) (yA b hb)
        · exact absurd (ha'.1.symm.trans hb'.1) hzy
        · exact ha'.2.trans hb'.2.symm
        · exact absurd ha'.1 hb'.1
        · exact absurd (hb'.1 ▸ ha'.2) (yA a ha)
        · exact absurd hb'.1 ha'.1
        · exact (mem_cls.1 ha'.2).2.symm.trans (mem_cls.1 hb'.2).2)
      (by
        intro j _
        by_cases hji : j = i
        · rw [hji, Ii]; exact indI
        by_cases hjX : j = X
        · rw [hjX, IX]
          intro a ha b hb hab
          rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
          · exact hab.ne (ha'.trans hb'.symm)
          · exact hzX b hb' (ha' ▸ hab)
          · exact hzX a ha' (hb' ▸ hab.symm)
          · exact hind X a ha' b hb' hab
        · rw [Io j hji hjX]; exact hind j)
      hd.2.1 hd.1
    have new : Rt F Y m k X c' := by
      refine ⟨h3, h4, hXm, fun t ht => ?_⟩
      by_cases htA : t ∈ A
      · rw [h6 t htA]
        by_cases hti : t = i
        · rw [hti, Ii, card_insert_of_notMem (fun hm => yA i hi (mem_of_mem_erase hm)),
            card_erase_add_one hz, if_neg (Ne.symm hXi), add_zero]
          exact h.card_ac hno hi
        by_cases htX : t = X
        · rw [htX, IX, card_insert_of_notMem (fun hm => hXi (zcls X hm)), if_pos rfl,
            h.card_ac hno hXA]
        · rw [Io t hti htX, if_neg htX, add_zero]; exact h.card_ac hno htA
      · obtain ⟨n, hn, rfl⟩ := h2 t ht htA
        rw [h7 n hn, if_neg (fun e' : e n = X => htA (e' ▸ hXA)), add_zero]
        exact hd.2.2 n hn
    -- the path from `X` to the root is still there
    have grow : ∀ j ∈ A, j ≠ i → cls Y c j ⊆ cls Y c' j := by
      intro j hj hji
      rw [h6 j hj]
      by_cases hjX : j = X
      · rw [hjX, IX]; exact subset_insert _ _
      · rw [Io j hji hjX]
    have path : ReflTransGen (Rf F Y Z c' m) X m := by
      obtain ⟨s, hs⟩ := RA.of_reach hX
      have : RA (Rf F Y Z c' m) m s X := hs.congr fun a _ b hb hbX hab => by
        obtain ⟨⟨ham, hab⟩, hai, hbi⟩ := hab
        have hbr : ReflTransGen (Rf F Y Z c m) b m :=
          rtg_mono (fun _ _ h => h.1) (hs.reach b hb)
        have haA : a ∈ A := mem_ac.2 ⟨ham, hbr.head ⟨ham, hab⟩⟩
        refine ⟨ham, ?_⟩
        rcases hab with ⟨hbm, w, hw, hwZ⟩ | ⟨hbm, harc⟩
        · exact Or.inl ⟨hbm, w, grow a haA hai hw, hwZ⟩
        · have hbA : b ∈ A := mem_ac.2 ⟨hbm, hbr⟩
          refine Or.inr ⟨hbm, arc_of_cls (grow a haA hai) ?_ harc⟩
          rw [h6 b hbA, Io b hbi hbX]
      exact this.reach X this.start_mem
    exact hno (new.finish path)

/-! ### Lemma K -/

theorem Rt.lemmaK_hall (h : Rt F Y m k x0 c) (hk : 1 ≤ k) {K : Finset α} (hKY : K ⊆ Y)
    (hKZ : ∀ v ∈ K, v ∉ Z) (hone : ∀ i < m, (K.filter fun v => c v = i).card = 1)
    (hH : ∀ S ⊆ K, S.Nonempty → ∃ v ∈ S, S.card + deg F (Y \ K) v ≤ m)
    (IH : Rt F (Y \ K) m (k - 1) x0 c → Finish F (Y \ K) Z m (k - 1)) : Finish F Y Z m k := by
  have sub : Rt F (Y \ K) m (k - 1) x0 c := by
    refine ⟨fun v hv => h.lt v (mem_sdiff.1 hv).1,
      fun u hu v hv => h.prop u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1, h.hx0, fun i hi => ?_⟩
    have e : cls (Y \ K) c i = cls Y c i \ (K.filter fun v => c v = i) := by
      ext v
      simp only [mem_cls, mem_sdiff, mem_filter]
      tauto
    have s : (K.filter fun v => c v = i) ⊆ cls Y c i := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      exact mem_cls.2 ⟨hKY h1, h2⟩
    rw [e, card_sdiff_of_subset s, hone i hi, h.card i hi]
    omega
  have cK : K.card = m := by
    rw [card_eq_sum_card_fiberwise (f := c) (t := range m)
      fun v hv => mem_coe.2 (mem_range.2 (h.lt v (hKY hv))),
      sum_congr rfl fun i hi => hone i (mem_range.1 hi), sum_const, card_range, smul_eq_mul,
      mul_one]
  obtain ⟨z, hzZ, d, hd⟩ := IH sub
  set W := (Y \ K).erase z with hW
  set free : ↥K → Finset ℕ := fun v =>
    (range m).filter fun j => ∀ w ∈ W, F.Adj v.1 w → d w ≠ j with hfree
  have hall : ∀ S : Finset ↥K, S.card ≤ (S.biUnion free).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    obtain ⟨v, hv, hle⟩ := hH (S.map (Function.Embedding.subtype _)) (by
      intro u hu
      obtain ⟨w, _, rfl⟩ := mem_map.1 hu
      exact w.2) (hS.map)
    obtain ⟨v, hvS, rfl⟩ := mem_map.1 hv
    rw [card_map] at hle
    refine le_trans ?_ (card_le_card (subset_biUnion_of_mem free hvS))
    have h1 : range m \ free v ⊆ (W.filter (F.Adj v.1)).image d := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
      rw [hfree] at hj2
      simp only [mem_filter, hj1, true_and, not_forall, not_not] at hj2
      obtain ⟨w, hw, ha, e⟩ := hj2
      exact mem_image.2 ⟨w, mem_filter.2 ⟨hw, ha⟩, e⟩
    have h2 : free v ⊆ range m := filter_subset _ _
    have h3 := (card_le_card h1).trans card_image_le
    rw [card_sdiff_of_subset h2, card_range] at h3
    have h5 : (W.filter (F.Adj v.1)).card ≤ deg F (Y \ K) v.1 :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    simp only [Function.Embedding.coe_subtype] at hle
    omega
  obtain ⟨f, finj, fmem⟩ := (all_card_le_biUnion_card_iff_exists_injective free).1 hall
  have fm : ∀ v, f v < m := fun v => mem_range.1 (mem_filter.1 (fmem v)).1
  set e : α → ℕ := fun v => if hv : v ∈ K then f ⟨v, hv⟩ else d v with he
  have eK : ∀ v (hv : v ∈ K), e v = f ⟨v, hv⟩ := fun v hv => dif_pos hv
  have eW : ∀ v, v ∉ K → e v = d v := fun v hv => dif_neg hv
  have zK : z ∉ K := fun hz => hKZ z hz hzZ
  have inW : ∀ v ∈ Y.erase z, v ∉ K → v ∈ W := fun v hv hvK => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hv
    exact mem_erase.2 ⟨h1, mem_sdiff.2 ⟨h2, hvK⟩⟩
  have fr : ∀ a (ha : a ∈ K), ∀ b ∈ W, F.Adj a b → d b ≠ f ⟨a, ha⟩ := fun a ha b hb hab =>
    (mem_filter.1 (fmem ⟨a, ha⟩)).2 b hb hab
  refine ⟨z, hzZ, e, fun v hv => ?_, fun a ha b hb hab => ?_, fun i hi => ?_⟩
  · by_cases hvK : v ∈ K
    · rw [eK v hvK]; exact fm _
    · rw [eW v hvK]; exact hd.1 v (inW v hv hvK)
  · by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
    · rw [eK a haK, eK b hbK]
      exact fun h' => hab.ne (congrArg Subtype.val (finj h'))
    · rw [eK a haK, eW b hbK]
      exact fun h' => fr a haK b (inW b hb hbK) hab h'.symm
    · rw [eW a haK, eK b hbK]
      exact fun h' => fr b hbK a (inW a ha haK) hab.symm h'
    · rw [eW a haK, eW b hbK]
      exact hd.2.1 a (inW a ha haK) b (inW b hb hbK) hab
  · -- each colour gets exactly one vertex of `K`
    obtain ⟨v, hv⟩ : ∃ v : ↥K, f v = i := by
      have : univ.image f = range m := by
        refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
        · obtain ⟨v, _, rfl⟩ := mem_image.1 hj
          exact mem_range.2 (fm v)
        · rw [card_image_of_injective _ finj, card_univ, Fintype.card_coe, cK, card_range]
      obtain ⟨v, _, hv⟩ := mem_image.1 (this ▸ mem_range.2 hi : i ∈ univ.image f)
      exact ⟨v, hv⟩
    have vY : v.1 ∈ Y.erase z :=
      mem_erase.2 ⟨fun h' => zK (h' ▸ v.2), hKY v.2⟩
    have eq : cls (Y.erase z) e i = insert v.1 (cls W d i) := by
      ext u
      rw [mem_insert, mem_cls, mem_cls]
      constructor
      · rintro ⟨hu, hc⟩
        by_cases huK : u ∈ K
        · rw [eK u huK] at hc
          exact Or.inl (congrArg Subtype.val (finj (hc.trans hv.symm)))
        · rw [eW u huK] at hc
          exact Or.inr ⟨inW u hu huK, hc⟩
      · rintro (rfl | ⟨hu, hc⟩)
        · exact ⟨vY, (eK _ v.2).trans hv⟩
        · have huK : u ∉ K := (mem_sdiff.1 (mem_of_mem_erase hu)).2
          exact ⟨mem_erase.2 ⟨(mem_erase.1 hu).1, (mem_sdiff.1 (mem_of_mem_erase hu)).1⟩,
            (eW u huK).trans hc⟩
    have : v.1 ∉ cls W d i := fun hm =>
      (mem_sdiff.1 (mem_of_mem_erase (mem_cls.1 hm).1)).2 v.2
    rw [eq, card_insert_of_notMem this, hd.2.2 i hi]
    omega

/-- **Lemma K.** Let `K` avoid `Z`, have one vertex in each class of a state, and at most `m - 1`
edges leaving it. If the rooted statement holds for class size `k - 1` on `Y \ K`, we are done. -/
theorem Rt.lemmaK (h : Rt F Y m k x0 c) (hk : 1 ≤ k) {K : Finset α} (hKY : K ⊆ Y)
    (hKZ : ∀ v ∈ K, v ∉ Z) (hone : ∀ i < m, (K.filter fun v => c v = i).card = 1)
    (hedge : ∑ v ∈ K, deg F (Y \ K) v < m)
    (IH : Rt F (Y \ K) m (k - 1) x0 c → Finish F (Y \ K) Z m (k - 1)) : Finish F Y Z m k := by
  refine h.lemmaK_hall hk hKY hKZ hone (fun S hSK hS => ?_) IH
  have cK : K.card = m := by
    rw [card_eq_sum_card_fiberwise (f := c) (t := range m)
      fun v hv => mem_coe.2 (mem_range.2 (h.lt v (hKY hv))),
      sum_congr rfl fun i hi => hone i (mem_range.1 hi), sum_const, card_range, smul_eq_mul,
      mul_one]
  have hSm : S.card ≤ m := cK ▸ card_le_card hSK
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ : ∃ t, m = S.card + t := ⟨m - S.card, by omega⟩
  have each : ∀ v ∈ S, t + 1 ≤ deg F (Y \ K) v := fun v hv => by
    have := hcon v hv
    omega
  have h1 := (sum_le_sum each).trans (sum_le_sum_of_subset (f := fun v => deg F (Y \ K) v) hSK)
  rw [sum_const, smul_eq_mul] at h1
  have h2 : m ≤ S.card * (t + 1) := by
    have := Nat.le_mul_of_pos_left t hS.card_pos
    have := hS.card_pos
    rw [Nat.mul_succ]
    omega
  omega

end CliqueFactors.Three

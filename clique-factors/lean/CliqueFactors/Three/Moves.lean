import CliqueFactors.Three.State

/-!
# Three deficient vertices: exchanges 1.2 and 1.3

Section 1 of `notes/T3-ALL-M-PROOF.md`, in the notation of `Three/State.lean`.
-/

namespace CliqueFactors.Three

open Finset Relation CliqueFactors
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {c : α → ℕ} {m k x0 : ℕ}

theorem Rt.indep (h : Rt F Y m k x0 c) (j : ℕ) : ∀ a ∈ cls Y c j, ∀ b ∈ cls Y c j, ¬ F.Adj a b :=
  fun a ha b hb hab => h.prop a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 hab
    ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)

/-- **The general exchange.** Replace the accessible class `i` by an independent `k`-set `I'` taken
from it and from the inaccessible part, move a further vertex `u` of the class along a path that
avoids `i`, and colour what is left. -/
theorem Rt.move (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q i X : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) (hi : i ∈ Ac F Y Z c m) {I' : Finset α} {u : α}
    {d : α → ℕ} (hsub : I' ⊆ Bk Y c (Ac F Y Z c m) ∪ cls Y c i)
    (hind' : ∀ a ∈ I', ∀ b ∈ I', ¬ F.Adj a b) (hcard : I'.card = k) (hu : u ∈ cls Y c i)
    (huI : u ∉ I') (hX : ReflTransGen (Rav F Y Z c m i) X m)
    (hmiss : (X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w))
    (hd : Equit F ((Bk Y c (Ac F Y Z c m) ∪ cls Y c i) \ insert u I') q k d) : False := by
  set A := Ac F Y Z c m with hA
  set R := (Bk Y c A ∪ cls Y c i) \ insert u I' with hR
  have uY : u ∈ Y := (mem_cls.1 hu).1
  have ucls : ∀ j, u ∈ cls Y c j → j = i := fun j hj =>
    (mem_cls.1 hj).2.symm.trans (mem_cls.1 hu).2
  -- vertices of the other accessible classes are neither in the inaccessible part nor in `i`
  have other : ∀ j ∈ A, j ≠ i → ∀ v ∈ cls Y c j, v ∉ Bk Y c A ∪ cls Y c i := by
    intro j hj hji v hv hvm
    rcases mem_union.1 hvm with hB | hI
    · exact (mem_bk.1 hB).2 ((mem_cls.1 hv).2 ▸ hj)
    · exact hji ((mem_cls.1 hv).2.symm.trans (mem_cls.1 hI).2)
  have inY : ∀ v ∈ Bk Y c A ∪ cls Y c i, v ∈ Y := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · exact (mem_bk.1 hv).1
    · exact (mem_cls.1 hv).1
  -- every vertex of `Y` is in another accessible class, in `I'`, is `u`, or is left over
  have split : ∀ v ∈ Y, v ≠ u → v ∈ R ∨ v ∈ I' ∨ ∃ j ∈ A, j ≠ i ∧ v ∈ cls Y c j := by
    intro v hvY hvu
    by_cases hI : v ∈ I'
    · exact Or.inr (Or.inl hI)
    by_cases hU : v ∈ Bk Y c A ∪ cls Y c i
    · exact Or.inl (mem_sdiff.2 ⟨hU, fun hm => (mem_insert.1 hm).elim hvu hI⟩)
    have hvA : c v ∈ A := by
      by_contra hv
      exact hU (mem_union_left _ (mem_bk.2 ⟨hvY, hv⟩))
    have hvi : c v ≠ i := fun e => hU (mem_union_right _ (mem_cls.2 ⟨hvY, e⟩))
    exact Or.inr (Or.inr ⟨c v, hvA, hvi, mem_cls.2 ⟨hvY, rfl⟩⟩)
  rcases hmiss with ⟨-, huZ⟩ | ⟨hXm, huX⟩
  · set I : ℕ → Finset α := fun j => if j = i then I' else cls Y c j with hI
    have Ii : I i = I' := if_pos rfl
    have Io : ∀ j, j ≠ i → I j = cls Y c j := fun j hj => if_neg hj
    have memI : ∀ j ∈ A, ∀ v ∈ I j, (j = i ∧ v ∈ I') ∨ (j ≠ i ∧ v ∈ cls Y c j) := by
      intro j _ v hv
      by_cases hji : j = i
      · exact Or.inl ⟨hji, by rwa [hji, Ii] at hv⟩
      · exact Or.inr ⟨hji, by rwa [Io j hji] at hv⟩
    obtain ⟨c', e, h1, h2, h3, h4, _, h6, h7⟩ := rebuild (F := F) (W := Y.erase u) (m := m)
      (J := A) (q := q) (Y := R) (I := I) (d := d) ac_subset hq
      (by
        intro v
        rw [mem_erase (s := Y)]
        constructor
        · rintro (hv | ⟨j, hj, hv⟩)
          · obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
            exact ⟨fun e => hv2 (e ▸ mem_insert_self _ _), inY v hv1⟩
          · rcases memI j hj v hv with ⟨_, hv⟩ | ⟨hji, hv⟩
            · exact ⟨fun e => huI (e ▸ hv), inY v (hsub hv)⟩
            · exact ⟨fun e => hji (ucls j (e ▸ hv)), (mem_cls.1 hv).1⟩
        · rintro ⟨hvu, hvY⟩
          rcases split v hvY hvu with hv | hv | ⟨j, hj, hji, hv⟩
          · exact Or.inl hv
          · exact Or.inr ⟨i, hi, by rwa [Ii]⟩
          · exact Or.inr ⟨j, hj, by rwa [Io j hji]⟩)
      (by
        intro j hj v hv hvR
        obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hvR
        rcases memI j hj v hv with ⟨_, hv⟩ | ⟨hji, hv⟩
        · exact hv2 (mem_insert_of_mem hv)
        · exact other j hj hji v hv hv1)
      (by
        intro a ha b hb v hva hvb
        rcases memI a ha v hva with ⟨e1, h1⟩ | ⟨n1, h1⟩ <;>
          rcases memI b hb v hvb with ⟨e2, h2⟩ | ⟨n2, h2⟩
        · exact e1.trans e2.symm
        · exact absurd (hsub h1) (other b hb n2 v h2)
        · exact absurd (hsub h2) (other a ha n1 v h1)
        · exact (mem_cls.1 h1).2.symm.trans (mem_cls.1 h2).2)
      (by
        intro j _
        by_cases hji : j = i
        · rw [hji, Ii]; exact hind'
        · rw [Io j hji]; exact h.indep j)
      hd.2.1 hd.1
    refine hno ⟨u, huZ, c', h3, h4, fun t ht => ?_⟩
    by_cases htA : t ∈ A
    · rw [h6 t htA]
      by_cases hti : t = i
      · rw [hti, Ii]; exact hcard
      · rw [Io t hti]; exact h.card_ac hno htA
    · obtain ⟨n, hn, rfl⟩ := h2 t ht htA
      rw [h7 n hn]; exact hd.2.2 n hn
  · have hXi : X ≠ i := by
      intro e
      rcases ReflTransGen.cases_head hX with e' | ⟨b, hb, _⟩
      · omega
      · exact hb.2.1 e
    have hXA : X ∈ A := mem_ac.2 ⟨hXm, rtg_mono (fun _ _ h => h.1) hX⟩
    set I : ℕ → Finset α := fun j => if j = i then I' else
      if j = X then insert u (cls Y c X) else cls Y c j with hI
    have Ii : I i = I' := if_pos rfl
    have IX : I X = insert u (cls Y c X) := by simp only [hI, if_neg hXi, if_true]
    have Io : ∀ j, j ≠ i → j ≠ X → I j = cls Y c j := fun j h1 h2 => by
      simp only [hI, if_neg h1, if_neg h2]
    have memI : ∀ j ∈ A, ∀ v ∈ I j,
        (j = i ∧ v ∈ I') ∨ (j = X ∧ v = u) ∨ (j ≠ i ∧ v ∈ cls Y c j) := by
      intro j _ v hv
      by_cases hji : j = i
      · exact Or.inl ⟨hji, by rwa [hji, Ii] at hv⟩
      by_cases hjX : j = X
      · rw [hjX, IX] at hv
        rcases mem_insert.1 hv with hv | hv
        · exact Or.inr (Or.inl ⟨hjX, hv⟩)
        · exact Or.inr (Or.inr ⟨hji, hjX ▸ hv⟩)
      · exact Or.inr (Or.inr ⟨hji, by rwa [Io j hji hjX] at hv⟩)
    have uR : u ∉ R := fun hm => (mem_sdiff.1 hm).2 (mem_insert_self _ _)
    obtain ⟨c', e, h1, h2, h3, h4, _, h6, h7⟩ := rebuild (F := F) (W := Y) (m := m)
      (J := A) (q := q) (Y := R) (I := I) (d := d) ac_subset hq
      (by
        intro v
        constructor
        · rintro (hv | ⟨j, hj, hv⟩)
          · exact inY v (mem_sdiff.1 hv).1
          · rcases memI j hj v hv with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩
            · exact inY v (hsub hv)
            · exact hv ▸ uY
            · exact (mem_cls.1 hv).1
        · intro hvY
          by_cases hvu : v = u
          · exact Or.inr ⟨X, hXA, by rw [IX, hvu]; exact mem_insert_self _ _⟩
          rcases split v hvY hvu with hv | hv | ⟨j, hj, hji, hv⟩
          · exact Or.inl hv
          · exact Or.inr ⟨i, hi, by rwa [Ii]⟩
          · refine Or.inr ⟨j, hj, ?_⟩
            by_cases hjX : j = X
            · rw [hjX, IX]; exact mem_insert_of_mem (hjX ▸ hv)
            · rwa [Io j hji hjX])
      (by
        intro j hj v hv hvR
        obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hvR
        rcases memI j hj v hv with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨hji, hv⟩
        · exact hv2 (mem_insert_of_mem hv)
        · exact uR (hv ▸ hvR)
        · exact other j hj hji v hv hv1)
      (by
        intro a ha b hb v hva hvb
        rcases memI a ha v hva with ⟨e1, h1⟩ | ⟨e1, h1⟩ | ⟨n1, h1⟩ <;>
          rcases memI b hb v hvb with ⟨e2, h2⟩ | ⟨e2, h2⟩ | ⟨n2, h2⟩
        · exact e1.trans e2.symm
        · exact absurd (h2 ▸ h1) huI
        · exact absurd (hsub h1) (other b hb n2 v h2)
        · exact absurd (h1 ▸ h2) huI
        · exact e1.trans e2.symm
        · exact absurd (ucls b (h1 ▸ h2)) n2
        · exact absurd (hsub h2) (other a ha n1 v h1)
        · exact absurd (ucls a (h2 ▸ h1)) n1
        · exact (mem_cls.1 h1).2.symm.trans (mem_cls.1 h2).2)
      (by
        intro j _
        by_cases hji : j = i
        · rw [hji, Ii]; exact hind'
        by_cases hjX : j = X
        · rw [hjX, IX]
          intro a ha b hb hab
          rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
          · exact hab.ne (ha'.trans hb'.symm)
          · exact huX b hb' (ha' ▸ hab)
          · exact huX a ha' (hb' ▸ hab.symm)
          · exact h.indep X a ha' b hb' hab
        · rw [Io j hji hjX]; exact h.indep j)
      hd.2.1 hd.1
    have new : Rt F Y m k X c' := by
      refine ⟨h3, h4, hXm, fun t ht => ?_⟩
      by_cases htA : t ∈ A
      · rw [h6 t htA]
        by_cases hti : t = i
        · rw [hti, Ii, if_neg (Ne.symm hXi), add_zero]; exact hcard
        by_cases htX : t = X
        · rw [htX, IX, card_insert_of_notMem (fun hm => hXi (ucls X hm)), if_pos rfl,
            h.card_ac hno hXA]
        · rw [Io t hti htX, if_neg htX, add_zero]; exact h.card_ac hno htA
      · obtain ⟨n, hn, rfl⟩ := h2 t ht htA
        rw [h7 n hn, if_neg (fun e' : e n = X => htA (e' ▸ hXA)), add_zero]
        exact hd.2.2 n hn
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

/-- **1.2 (exact exchange).** Let `y1`, `y2` be non-adjacent vertices outside the accessible part
whose only neighbour in the class `i` is `z`, and `u ≠ z` an outlet vertex of `i`. If the
inaccessible part with `y1`, `y2` replaced by `z` can be coloured, we are done. -/
theorem Rt.exact (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q i X : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) (hi : i ∈ Ac F Y Z c m) {y1 y2 z u : α} {d : α → ℕ}
    (hy1 : y1 ∈ Bk Y c (Ac F Y Z c m)) (hy2 : y2 ∈ Bk Y c (Ac F Y Z c m)) (hne : y1 ≠ y2)
    (hyy : ¬ F.Adj y1 y2) (hz : z ∈ cls Y c i)
    (s1 : ∀ w ∈ cls Y c i, F.Adj y1 w → w = z) (s2 : ∀ w ∈ cls Y c i, F.Adj y2 w → w = z)
    (hu : u ∈ cls Y c i) (huz : u ≠ z) (hX : ReflTransGen (Rav F Y Z c m i) X m)
    (hmiss : (X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w))
    (hd : Equit F (insert z (((Bk Y c (Ac F Y Z c m)).erase y1).erase y2)) q k d) : False := by
  set A := Ac F Y Z c m with hA
  have disj : ∀ v ∈ cls Y c i, v ∉ Bk Y c A := fun v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hi)
  set J := ((cls Y c i).erase z).erase u with hJ
  have memJ : ∀ v ∈ J, v ∈ cls Y c i ∧ v ≠ z ∧ v ≠ u := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hv
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    exact ⟨h4, h3, h1⟩
  have y1J : y1 ∉ J := fun hm => disj y1 (memJ _ hm).1 hy1
  have y2J : y2 ∉ J := fun hm => disj y2 (memJ _ hm).1 hy2
  have noadj : ∀ y, (∀ w ∈ cls Y c i, F.Adj y w → w = z) → ∀ v ∈ J, ¬ F.Adj y v :=
    fun y s v hv ha => (memJ v hv).2.1 (s v (memJ v hv).1 ha)
  refine h.move hno (i := i) (X := X) (u := u) (I' := insert y1 (insert y2 J)) (d := d) hq hi
    ?_ ?_ ?_ hu ?_ hX hmiss ?_
  · intro v hv
    rcases mem_insert.1 hv with e | hv
    · exact mem_union_left _ (e ▸ hy1)
    rcases mem_insert.1 hv with e | hv
    · exact mem_union_left _ (e ▸ hy2)
    · exact mem_union_right _ (memJ v hv).1
  · intro a ha b hb hab
    simp only [mem_insert] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact hab.ne (ha.trans hb.symm)
    · exact hyy (ha ▸ hb ▸ hab)
    · exact noadj y1 s1 b hb (ha ▸ hab)
    · exact hyy (ha ▸ hb ▸ hab.symm)
    · exact hab.ne (ha.trans hb.symm)
    · exact noadj y2 s2 b hb (ha ▸ hab)
    · exact noadj y1 s1 a ha (hb ▸ hab.symm)
    · exact noadj y2 s2 a ha (hb ▸ hab.symm)
    · exact h.indep i a (memJ a ha).1 b (memJ b hb).1 hab
  · have hzu : z ∈ (cls Y c i).erase u := mem_erase.2 ⟨huz.symm, hz⟩
    have c1 : J.card + 2 = (cls Y c i).card := by
      have a1 := card_erase_add_one hzu
      have a2 := card_erase_add_one hu
      rw [hJ, erase_right_comm]
      omega
    rw [card_insert_of_notMem (fun hm => (mem_insert.1 hm).elim hne y1J),
      card_insert_of_notMem y2J]
    have := h.card_ac hno hi
    omega
  · intro hm
    simp only [mem_insert] at hm
    rcases hm with e | e | hm
    · exact disj u hu (e ▸ hy1)
    · exact disj u hu (e ▸ hy2)
    · exact (memJ u hm).2.2 rfl
  · have e : (Bk Y c A ∪ cls Y c i) \ insert u (insert y1 (insert y2 J)) =
        insert z (((Bk Y c A).erase y1).erase y2) := by
      ext v
      simp only [mem_sdiff, mem_union, mem_insert, mem_erase, hJ, not_or]
      constructor
      · rintro ⟨hv | hv, hvu, hv1, hv2, hvJ⟩
        · exact Or.inr ⟨hv2, hv1, hv⟩
        · exact Or.inl (by_contra fun hvz => hvJ ⟨hvu, hvz, hv⟩)
      · rintro (e | ⟨hv2, hv1, hv⟩)
        · have hvz : v ∈ cls Y c i := e ▸ hz
          exact ⟨Or.inr hvz, fun e' => huz (e'.symm.trans e), fun e' => disj v hvz (e' ▸ hy1),
            fun e' => disj v hvz (e' ▸ hy2), fun h' => h'.2.1 e⟩
        · exact ⟨Or.inl hv, fun e' => disj u hu (e' ▸ hv), hv1, hv2,
            fun h' => disj v h'.2.2 hv⟩
    rw [e]; exact hd

/-- the arcs that survive replacing `z` by `y` in the class `i` -/
def Rkeep (F : SimpleGraph α) (Y Z : Finset α) (c : α → ℕ) (m i : ℕ) (y : α) (a b : ℕ) : Prop :=
  Rf F Y Z c m a b ∧ a ≠ i ∧ (b = i → ∃ v ∈ cls Y c a, (∀ w ∈ cls Y c i, ¬ F.Adj v w) ∧ ¬ F.Adj v y)

/-- Move `z` of the class `i` outside and `y1` into the class. If the outside can then be coloured
with one class too large, this is a state, and the class of `y2` has an arc to the new class. -/
theorem Rt.trade (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q i n0 : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) (hi : i ∈ Ac F Y Z c m) {y1 y2 z : α} {d' : α → ℕ}
    (hy1 : y1 ∈ Bk Y c (Ac F Y Z c m)) (hy2 : y2 ∈ Bk Y c (Ac F Y Z c m)) (hne : y1 ≠ y2)
    (hyy : ¬ F.Adj y1 y2) (hz : z ∈ cls Y c i)
    (s1 : ∀ w ∈ cls Y c i, F.Adj y1 w → w = z) (s2 : ∀ w ∈ cls Y c i, F.Adj y2 w → w = z)
    (ov : Over F (insert z ((Bk Y c (Ac F Y Z c m)).erase y1)) q k n0 d') :
    ∃ c' x0', Rt F Y m k x0' c' ∧
      (∀ j ∈ Ac F Y Z c m, j ≠ i → cls Y c' j = cls Y c j) ∧
      cls Y c' i = insert y1 ((cls Y c i).erase z) ∧
      ∃ t < m, t ∉ Ac F Y Z c m ∧ c' y2 = t ∧ Arc F Y c' t i := by
  set A := Ac F Y Z c m with hA
  have disj : ∀ j ∈ A, ∀ v ∈ cls Y c j, v ∉ Bk Y c A := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  set R := insert z ((Bk Y c A).erase y1) with hR
  set I : ℕ → Finset α := fun j => if j = i then insert y1 ((cls Y c i).erase z) else cls Y c j
    with hI
  have Ii : I i = insert y1 ((cls Y c i).erase z) := if_pos rfl
  have Io : ∀ j, j ≠ i → I j = cls Y c j := fun j hj => if_neg hj
  have memI : ∀ j ∈ A, ∀ v ∈ I j,
      (j = i ∧ v = y1) ∨ (v ≠ z ∧ v ∈ cls Y c j) := by
    intro j _ v hv
    by_cases hji : j = i
    · rw [hji, Ii] at hv
      rcases mem_insert.1 hv with hv | hv
      · exact Or.inl ⟨hji, hv⟩
      · obtain ⟨h1, h2⟩ := mem_erase.1 hv
        exact Or.inr ⟨h1, hji ▸ h2⟩
    · rw [Io j hji] at hv
      exact Or.inr ⟨fun e => hji ((mem_cls.1 (e ▸ hv)).2.symm.trans (mem_cls.1 hz).2), hv⟩
  obtain ⟨c', e, h1, h2, h3, h4, _, h6, h7⟩ := rebuild (F := F) (W := Y) (m := m)
    (J := A) (q := q) (Y := R) (I := I) (d := d') ac_subset hq
    (by
      intro v
      constructor
      · rintro (hv | ⟨j, hj, hv⟩)
        · rcases mem_insert.1 hv with hv | hv
          · exact hv ▸ (mem_cls.1 hz).1
          · exact (mem_bk.1 (mem_of_mem_erase hv)).1
        · rcases memI j hj v hv with ⟨_, hv⟩ | ⟨_, hv⟩
          · exact hv ▸ (mem_bk.1 hy1).1
          · exact (mem_cls.1 hv).1
      · intro hvY
        by_cases hvz : v = z
        · exact Or.inl (mem_insert.2 (Or.inl hvz))
        by_cases hvy : v = y1
        · exact Or.inr ⟨i, hi, by rw [Ii, hvy]; exact mem_insert_self _ _⟩
        by_cases hvA : c v ∈ A
        · refine Or.inr ⟨c v, hvA, ?_⟩
          by_cases hvi : c v = i
          · rw [hvi, Ii]
            exact mem_insert_of_mem (mem_erase.2 ⟨hvz, mem_cls.2 ⟨hvY, hvi⟩⟩)
          · rw [Io _ hvi]; exact mem_cls.2 ⟨hvY, rfl⟩
        · exact Or.inl (mem_insert_of_mem (mem_erase.2 ⟨hvy, mem_bk.2 ⟨hvY, hvA⟩⟩)))
    (by
      intro j hj v hv hvR
      rcases memI j hj v hv with ⟨_, hv⟩ | ⟨hvz, hv⟩
      · rcases mem_insert.1 hvR with h' | h'
        · exact disj i hi z hz (h' ▸ hv ▸ hy1)
        · exact (mem_erase.1 h').1 hv
      · rcases mem_insert.1 hvR with h' | h'
        · exact hvz h'
        · exact disj j hj v hv (mem_of_mem_erase h'))
    (by
      intro a ha b hb v hva hvb
      rcases memI a ha v hva with ⟨e1, h1⟩ | ⟨_, h1⟩ <;>
        rcases memI b hb v hvb with ⟨e2, h2⟩ | ⟨_, h2⟩
      · exact e1.trans e2.symm
      · exact absurd (h1 ▸ hy1) (disj b hb v h2)
      · exact absurd (h2 ▸ hy1) (disj a ha v h1)
      · exact (mem_cls.1 h1).2.symm.trans (mem_cls.1 h2).2)
    (by
      intro j _
      by_cases hji : j = i
      · rw [hji, Ii]
        intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact hab.ne (ha'.trans hb'.symm)
        · obtain ⟨h1, h2⟩ := mem_erase.1 hb'
          exact h1 (s1 b h2 (ha' ▸ hab))
        · obtain ⟨h1, h2⟩ := mem_erase.1 ha'
          exact h1 (s1 a h2 (hb' ▸ hab.symm))
        · exact h.indep i a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
      · rw [Io j hji]; exact h.indep j)
    ov.prop ov.lt
  have en0 := h1 n0 ov.hn
  have new : Rt F Y m k (e n0) c' := by
    refine ⟨h3, h4, en0.1, fun t ht => ?_⟩
    by_cases htA : t ∈ A
    · rw [h6 t htA, if_neg (fun e' : t = e n0 => en0.2 (e' ▸ htA)), add_zero]
      by_cases hti : t = i
      · rw [hti, Ii, card_insert_of_notMem (fun hm => disj i hi y1 (mem_of_mem_erase hm) hy1),
          card_erase_add_one hz]
        exact h.card_ac hno hi
      · rw [Io t hti]; exact h.card_ac hno htA
    · obtain ⟨n, hn, rfl⟩ := h2 t ht htA
      rw [h7 n hn, ov.card n hn]
      congr 1
      by_cases hnn : n = n0
      · rw [if_pos hnn, if_pos (by rw [hnn])]
      · rw [if_neg hnn, if_neg (fun e' => ?_)]
        have hne' : (cls R d' n0).Nonempty := card_pos.1 (by rw [ov.card n0 ov.hn]; simp)
        obtain ⟨v, hv⟩ := hne'
        have hv' := hv
        rw [← h7 n0 ov.hn, ← e', h7 n hn] at hv'
        exact hnn ((mem_cls.1 hv').2.symm.trans (mem_cls.1 hv).2)
  have keepcls : ∀ j ∈ A, j ≠ i → cls Y c' j = cls Y c j := fun j hj hji => by
    rw [h6 j hj, Io j hji]
  have newi : cls Y c' i = insert y1 ((cls Y c i).erase z) := by rw [h6 i hi, Ii]
  -- the class of `y2` has an arc into the new class `i`
  have y2R : y2 ∈ R := mem_insert_of_mem (mem_erase.2 ⟨hne.symm, hy2⟩)
  set t := c' y2 with ht
  have y2Y : y2 ∈ Y := (mem_bk.1 hy2).1
  have tm : t < m := h3 y2 y2Y
  have tA : t ∉ A := by
    intro htA
    have : y2 ∈ cls Y c' t := mem_cls.2 ⟨y2Y, rfl⟩
    rw [h6 t htA] at this
    rcases memI t htA y2 this with ⟨_, e'⟩ | ⟨_, hv⟩
    · exact hne e'.symm
    · exact disj t htA y2 hv hy2
  refine ⟨c', e n0, new, keepcls, newi, t, tm, tA, rfl,
    arc_iff.2 ⟨fun e' => tA (e' ▸ hi), y2, mem_cls.2 ⟨y2Y, rfl⟩, fun w hw => ?_⟩⟩
  rw [newi] at hw
  rcases mem_insert.1 hw with e' | hw
  · exact e' ▸ fun ha => hyy ha.symm
  · obtain ⟨h1', h2'⟩ := mem_erase.1 hw
    exact fun ha => h1' (s2 w h2' ha)

/-- **1.3 (gain).** Let `z` in the class `i` have at most `q` neighbours outside the accessible
part, `q` being the number of the other classes, and let `y1`, `y2` be non-adjacent vertices there
whose only neighbour in `i` is `z`. If every accessible class keeps a path, then either we are done
or there is a state with more accessible classes, the other old classes unchanged. -/
theorem Rt.gain (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q i X : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) (hi : i ∈ Ac F Y Z c m) {y1 y2 z u : α} {d : α → ℕ}
    (hy1 : y1 ∈ Bk Y c (Ac F Y Z c m)) (hy2 : y2 ∈ Bk Y c (Ac F Y Z c m)) (hne : y1 ≠ y2)
    (hyy : ¬ F.Adj y1 y2) (hz : z ∈ cls Y c i)
    (s1 : ∀ w ∈ cls Y c i, F.Adj y1 w → w = z) (s2 : ∀ w ∈ cls Y c i, F.Adj y2 w → w = z)
    (hzy1 : F.Adj y1 z) (hN : deg F (Bk Y c (Ac F Y Z c m)) z ≤ q)
    (hd : Equit F ((Bk Y c (Ac F Y Z c m)).erase y1) q k d)
    (hu : u ∈ cls Y c i) (huz : u ≠ z) (hX : ReflTransGen (Rav F Y Z c m i) X m)
    (hmiss : (X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w))
    (keep : ∀ j ∈ Ac F Y Z c m, ReflTransGen (Rkeep F Y Z c m i y1) j m ∨
      ReflTransGen (Rkeep F Y Z c m i y1) j i) :
    ∃ c' x0', Rt F Y m k x0' c' ∧ Ac F Y Z c m ⊂ Ac F Y Z c' m ∧
      (∀ j ∈ Ac F Y Z c m, j ≠ i → cls Y c' j = cls Y c j) ∧
      cls Y c' i = insert y1 ((cls Y c i).erase z) := by
  set A := Ac F Y Z c m with hA
  have disj : ∀ j ∈ A, ∀ v ∈ cls Y c j, v ∉ Bk Y c A := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  have zB : z ∉ (Bk Y c A).erase y1 := fun hm => disj i hi z hz (mem_of_mem_erase hm)
  have zdeg : deg F ((Bk Y c A).erase y1) z < q := by
    have e : ((Bk Y c A).erase y1).filter (F.Adj z) = ((Bk Y c A).filter (F.Adj z)).erase y1 :=
      filter_erase _ _ _
    have mem : y1 ∈ (Bk Y c A).filter (F.Adj z) := mem_filter.2 ⟨hy1, hzy1.symm⟩
    have := card_erase_add_one mem
    unfold deg at hN ⊢
    rw [e]; omega
  obtain ⟨d', n0, ov⟩ := insert_free hd zB zdeg
  obtain ⟨c', x0', new, keepcls, newi, t, tm, tA, -, tarc⟩ :=
    h.trade hno hq hi hy1 hy2 hne hyy hz s1 s2 ov
  refine ⟨c', x0', new, ?_, keepcls, newi⟩
  -- the surviving arcs
  have keptA : ∀ a b, Rkeep F Y Z c m i y1 a b → (b = m ∨ b ∈ A) → a ∈ A := by
    rintro a b ⟨⟨ha, hab⟩, _, _⟩ hb
    refine mem_ac.2 ⟨ha, ?_⟩
    have hbr : ReflTransGen (Rf F Y Z c m) b m := by
      rcases hb with hb | hb
      · rw [hb]
      · exact (mem_ac.1 hb).2
    exact hbr.head ⟨ha, hab⟩
  have trans : ∀ a b, Rkeep F Y Z c m i y1 a b → (b = m ∨ b ∈ A) → Rf F Y Z c' m a b := by
    intro a b hab hb
    have haA := keptA a b hab hb
    obtain ⟨⟨ha, harc⟩, hai, hbi⟩ := hab
    refine ⟨ha, ?_⟩
    rcases harc with ⟨hbm, w, hw, hwZ⟩ | ⟨hbm, harc⟩
    · exact Or.inl ⟨hbm, w, by rwa [keepcls a haA hai], hwZ⟩
    refine Or.inr ⟨hbm, ?_⟩
    have hbA : b ∈ A := hb.resolve_left hbm.ne
    by_cases hbi' : b = i
    · obtain ⟨v, hv, hvi, hvy⟩ := hbi hbi'
      rw [arc_iff]
      refine ⟨(arc_iff.1 harc).1, v, by rwa [keepcls a haA hai], fun w hw => ?_⟩
      rw [hbi', newi] at hw
      rcases mem_insert.1 hw with e' | hw
      · exact e' ▸ hvy
      · exact hvi w (mem_of_mem_erase hw)
    · exact arc_of_cls (keepcls a haA hai).ge (keepcls b hbA hbi').le harc
  have lift : ∀ t, (t = m ∨ t ∈ A) → ∀ a, ReflTransGen (Rkeep F Y Z c m i y1) a t →
      (a = m ∨ a ∈ A) ∧ ReflTransGen (Rf F Y Z c' m) a t := by
    intro t ht a hat
    induction hat using ReflTransGen.head_induction_on with
    | refl => exact ⟨ht, .refl⟩
    | @head a b hab _ ih =>
      exact ⟨Or.inr (keptA a b hab ih.1), ih.2.head (trans a b hab ih.1)⟩
  have hXi : X ≠ i := by
    intro e'
    rcases ReflTransGen.cases_head hX with e'' | ⟨b, hb, _⟩
    · have := (mem_ac.1 hi).1
      omega
    · exact hb.2.1 e'
  have avoid : ∀ a b, Rav F Y Z c m i a b → Rkeep F Y Z c m i y1 a b :=
    fun a b hab => ⟨hab.1, hab.2.1, fun e' => absurd e' hab.2.2⟩
  have hXm : X = m ∨ X ∈ A := by
    rcases hmiss with ⟨e', _⟩ | ⟨hXm, _⟩
    · exact Or.inl e'
    · exact Or.inr (mem_ac.2 ⟨hXm, rtg_mono (fun _ _ h => h.1) hX⟩)
  have pX : ReflTransGen (Rf F Y Z c' m) X m :=
    (lift m (Or.inl rfl) X (rtg_mono avoid hX)).2
  have pi : ReflTransGen (Rf F Y Z c' m) i m := by
    have im : i < m := (mem_ac.1 hi).1
    have ui : u ∈ cls Y c' i := by
      rw [newi]
      exact mem_insert_of_mem (mem_erase.2 ⟨huz, hu⟩)
    refine pX.head ⟨im, ?_⟩
    rcases hmiss with ⟨e', huZ⟩ | ⟨hXm', huX⟩
    · exact Or.inl ⟨e', u, ui, huZ⟩
    have hXA : X ∈ A := hXm.resolve_left hXm'.ne
    refine Or.inr ⟨hXm', arc_iff.2 ⟨hXi.symm, u, ui, fun w hw => huX w ?_⟩⟩
    rwa [keepcls X hXA hXi] at hw
  have old : ∀ j ∈ A, j ∈ Ac F Y Z c' m := by
    intro j hj
    refine mem_ac.2 ⟨(mem_ac.1 hj).1, ?_⟩
    rcases keep j hj with p | p
    · exact (lift m (Or.inl rfl) j p).2
    · exact (lift i (Or.inr hi) j p).2.trans pi
  refine (ssubset_iff_of_subset old).2
    ⟨t, mem_ac.2 ⟨tm, pi.head ⟨tm, Or.inr ⟨(mem_ac.1 hi).1, tarc⟩⟩⟩, tA⟩

end CliqueFactors.Three

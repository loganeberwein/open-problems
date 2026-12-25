import CliqueFactors.Three.Moves
import CliqueFactors.Two.Reduction

/-!
# Three deficient vertices: throwing out a high vertex

Section 1.4 of `notes/T3-ALL-M-PROOF.md`.
-/

namespace CliqueFactors.Three

open Finset Relation CliqueFactors
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {c : α → ℕ} {m k x0 : ℕ}

/-- **1.4 (throwing out a high vertex).** Let `x` in the accessible class `i` have at most `2q`
neighbours outside, `q` being the number of the other classes, let `y1`, `y2` be non-adjacent
vertices there whose only neighbour in `i` is `x`, and let the vertices outside have normal degree.
Then either we are done, or there is a state in which `x` is replaced by `y1`, the other accessible
classes are unchanged, and the class of `y2` has an arc to the new class. -/
theorem Rt.throwOut (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q i X : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) (hi : i ∈ Ac F Y Z c m) {y1 y2 x u : α} {d : α → ℕ}
    (hy1 : y1 ∈ Bk Y c (Ac F Y Z c m)) (hy2 : y2 ∈ Bk Y c (Ac F Y Z c m)) (hne : y1 ≠ y2)
    (hyy : ¬ F.Adj y1 y2) (hx : x ∈ cls Y c i)
    (s1 : ∀ w ∈ cls Y c i, F.Adj y1 w → w = x) (s2 : ∀ w ∈ cls Y c i, F.Adj y2 w → w = x)
    (hxy1 : F.Adj y1 x) (hN : deg F (Bk Y c (Ac F Y Z c m)) x ≤ 2 * q)
    (hnorm : ∀ v ∈ Bk Y c (Ac F Y Z c m), deg F Y v + 1 ≤ m)
    (hd : Equit F ((Bk Y c (Ac F Y Z c m)).erase y1) q k d)
    (hu : u ∈ cls Y c i) (hux : u ≠ x) (hX : ReflTransGen (Rav F Y Z c m i) X m)
    (hmiss : (X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w)) :
    ∃ c' x0', Rt F Y m k x0' c' ∧
      (∀ j ∈ Ac F Y Z c m, j ≠ i → cls Y c' j = cls Y c j) ∧
      cls Y c' i = insert y1 ((cls Y c i).erase x) ∧
      ∃ t < m, t ∉ Ac F Y Z c m ∧ c' y2 = t ∧ Arc F Y c' t i := by
  set A := Ac F Y Z c m with hA
  set B' := (Bk Y c A).erase y1 with hB'
  have disj : ∀ j ∈ A, ∀ v ∈ cls Y c j, v ∉ Bk Y c A := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  have xB : x ∉ B' := fun hm => disj i hi x hx (mem_of_mem_erase hm)
  suffices H : ∃ d' n0, Over F (insert x B') q k n0 d' by
    obtain ⟨d', n0, ov⟩ := H
    exact h.trade hno hq hi hy1 hy2 hne hyy hx s1 s2 ov
  -- `x` has fewer than `2q` neighbours in `B'`, so some class has at most one of them
  have xdeg : (B'.filter (F.Adj x)).card < 2 * q := by
    have e : B'.filter (F.Adj x) = ((Bk Y c A).filter (F.Adj x)).erase y1 := filter_erase _ _ _
    have mem : y1 ∈ (Bk Y c A).filter (F.Adj x) := mem_filter.2 ⟨hy1, hxy1.symm⟩
    have := card_erase_add_one mem
    unfold deg at hN
    rw [e]; omega
  obtain ⟨n, hn, hn1⟩ : ∃ n < q, ((B'.filter (F.Adj x)).filter fun v => d v = n).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hsum := card_eq_sum_card_fiberwise (s := B'.filter (F.Adj x)) (t := range q) (f := d)
      (fun v hv => mem_range.2 (hd.1 v (mem_filter.1 hv).1))
    have h2 : ∑ _n ∈ range q, 2 ≤
        ∑ n ∈ range q, ((B'.filter (F.Adj x)).filter fun v => d v = n).card :=
      sum_le_sum fun n hn => hcon n (mem_range.1 hn)
    rw [← hsum, sum_const, card_range, smul_eq_mul] at h2
    omega
  rcases Finset.eq_empty_or_nonempty ((B'.filter (F.Adj x)).filter fun v => d v = n) with h0 | h0
  · refine ⟨_, _, insert_at hd xB hn fun w hw hdw hadj => ?_⟩
    exact notMem_empty w (h0 ▸ mem_filter.2 ⟨mem_filter.2 ⟨hw, hadj⟩, hdw⟩)
  obtain ⟨w, hw⟩ := h0
  have only : ∀ v ∈ B', d v = d w → F.Adj x v → v = w := by
    intro v hv hdv hav
    have hwn := (mem_filter.1 hw).2
    exact card_le_one.1 hn1 v (mem_filter.2 ⟨mem_filter.2 ⟨hv, hav⟩, hdv.trans hwn⟩) w hw
  have wB' : w ∈ B' := (mem_filter.1 (mem_filter.1 hw).1).1
  have xw : F.Adj x w := (mem_filter.1 (mem_filter.1 hw).1).2
  have wB : w ∈ Bk Y c A := mem_of_mem_erase wB'
  obtain ⟨d1, hd1⟩ := swap_unique hd xB wB' only
  have wx : w ≠ x := fun e => xB (e ▸ wB')
  by_cases hfree : ∀ v ∈ insert y1 ((cls Y c i).erase x), ¬ F.Adj w v
  · -- `w` can join the new class, and the outlet vertex starts the shift
    exfalso
    have wI : w ∉ cls Y c i := fun hm => disj i hi w hm wB
    have y1I : y1 ∉ cls Y c i := fun hm => disj i hi y1 hm hy1
    set J := ((cls Y c i).erase x).erase u with hJ
    have memJ : ∀ v ∈ J, v ∈ cls Y c i ∧ v ≠ x ∧ v ≠ u := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hv
      obtain ⟨h3, h4⟩ := mem_erase.1 h2
      exact ⟨h4, h3, h1⟩
    have y1J : y1 ∉ J := fun hm => y1I (memJ _ hm).1
    have wJ : w ∉ J := fun hm => wI (memJ _ hm).1
    have wy1 : w ≠ y1 := (mem_erase.1 wB').1
    have nwJ : ∀ v ∈ J, ¬ F.Adj w v := fun v hv =>
      hfree v (mem_insert_of_mem (mem_erase.2 ⟨(memJ v hv).2.1, (memJ v hv).1⟩))
    have nwy : ¬ F.Adj w y1 := hfree y1 (mem_insert_self _ _)
    have ny : ∀ v ∈ J, ¬ F.Adj y1 v := fun v hv ha => (memJ v hv).2.1 (s1 v (memJ v hv).1 ha)
    refine h.move hno (i := i) (X := X) (u := u) (I' := insert w (insert y1 J)) (d := d1) hq hi
      ?_ ?_ ?_ hu ?_ hX hmiss ?_
    · intro v hv
      rcases mem_insert.1 hv with e | hv
      · exact mem_union_left _ (e ▸ wB)
      rcases mem_insert.1 hv with e | hv
      · exact mem_union_left _ (e ▸ hy1)
      · exact mem_union_right _ (memJ v hv).1
    · intro a ha b hb hab
      simp only [mem_insert] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      · exact hab.ne (ha.trans hb.symm)
      · exact nwy (ha ▸ hb ▸ hab)
      · exact nwJ b hb (ha ▸ hab)
      · exact nwy (ha ▸ hb ▸ hab.symm)
      · exact hab.ne (ha.trans hb.symm)
      · exact ny b hb (ha ▸ hab)
      · exact nwJ a ha (hb ▸ hab.symm)
      · exact ny a ha (hb ▸ hab.symm)
      · exact h.indep i a (memJ a ha).1 b (memJ b hb).1 hab
    · have hxu : x ∈ (cls Y c i).erase u := mem_erase.2 ⟨hux.symm, hx⟩
      have c1 : J.card + 2 = (cls Y c i).card := by
        have a1 := card_erase_add_one hxu
        have a2 := card_erase_add_one hu
        rw [hJ, erase_right_comm]
        omega
      rw [card_insert_of_notMem (fun hm => (mem_insert.1 hm).elim wy1 wJ),
        card_insert_of_notMem y1J]
      have := h.card_ac hno hi
      omega
    · intro hm
      simp only [mem_insert] at hm
      rcases hm with e | e | hm
      · exact disj i hi u hu (e ▸ wB)
      · exact disj i hi u hu (e ▸ hy1)
      · exact (memJ u hm).2.2 rfl
    · have e : (Bk Y c A ∪ cls Y c i) \ insert u (insert w (insert y1 J)) =
          (insert x B').erase w := by
        ext v
        simp only [mem_sdiff, mem_union, mem_insert, mem_erase, hJ, hB', not_or]
        constructor
        · rintro ⟨hv | hv, hvu, hvw, hvy, hvJ⟩
          · exact ⟨hvw, Or.inr ⟨hvy, hv⟩⟩
          · exact ⟨hvw, Or.inl (by_contra fun hvx => hvJ ⟨hvu, hvx, hv⟩)⟩
        · rintro ⟨hvw, e | ⟨hvy, hv⟩⟩
          · have hvx : v ∈ cls Y c i := e ▸ hx
            exact ⟨Or.inr hvx, fun e' => hux (e'.symm.trans e), hvw,
              fun e' => y1I (e' ▸ hvx), fun h' => h'.2.1 e⟩
          · exact ⟨Or.inl hv, fun e' => disj i hi u hu (e' ▸ hv), hvw, hvy,
              fun h' => disj i hi v h'.2.2 hv⟩
      rw [e]; exact hd1
  · -- `w` has a neighbour there, hence few neighbours outside, and it has a free class
    push Not at hfree
    obtain ⟨v0, hv0, wv0⟩ := hfree
    have other : ∀ j ∈ A.erase i, ∃ v ∈ cls Y c j, F.Adj w v := fun j hj =>
      h.hits wB (mem_of_mem_erase hj)
    haveI : Nonempty α := ⟨x⟩
    choose! f hf hfadj using other
    have wdeg : (B'.filter (F.Adj w)).card + (A.card + 1) ≤ deg F Y w := by
      have v0x : v0 ≠ x := by
        rcases mem_insert.1 hv0 with e | hm
        · exact e ▸ fun e' => disj i hi x hx (e' ▸ hy1)
        · exact (mem_erase.1 hm).1
      have v0B : v0 ∉ B' := by
        rcases mem_insert.1 hv0 with e | hm
        · exact fun hm => (mem_erase.1 hm).1 e
        · exact fun hm' => disj i hi v0 (mem_of_mem_erase hm) (mem_of_mem_erase hm')
      have v0Y : v0 ∈ Y := by
        rcases mem_insert.1 hv0 with e | hm
        · exact e ▸ (mem_bk.1 hy1).1
        · exact (mem_cls.1 (mem_of_mem_erase hm)).1
      have v0j : ∀ j ∈ A.erase i, f j ≠ v0 := by
        intro j hj e
        have hm := hf j hj
        rw [e] at hm
        rcases mem_insert.1 hv0 with e' | hm'
        · exact disj j (mem_of_mem_erase hj) v0 hm (e' ▸ hy1)
        · exact (mem_erase.1 hj).1
            ((mem_cls.1 hm).2.symm.trans (mem_cls.1 (mem_of_mem_erase hm')).2)
      have xj : ∀ j ∈ A.erase i, f j ≠ x := by
        intro j hj e
        have hm := hf j hj
        rw [e] at hm
        exact (mem_erase.1 hj).1 ((mem_cls.1 hm).2.symm.trans (mem_cls.1 hx).2)
      set T := insert x (insert v0 ((A.erase i).image f)) with hT
      have Tc : T.card = A.card + 1 := by
        have inj : Set.InjOn f (A.erase i) := by
          intro a ha b hb e
          have h1 := (mem_cls.1 (hf a ha)).2
          have h2 := (mem_cls.1 (hf b hb)).2
          rw [← h1, ← h2, e]
        have x1 : x ∉ insert v0 ((A.erase i).image f) := by
          intro hm
          rcases mem_insert.1 hm with e | hm
          · exact v0x e.symm
          · obtain ⟨j, hj, e⟩ := mem_image.1 hm
            exact xj j hj e
        have x2 : v0 ∉ (A.erase i).image f := by
          intro hm
          obtain ⟨j, hj, e⟩ := mem_image.1 hm
          exact v0j j hj e
        rw [hT, card_insert_of_notMem x1, card_insert_of_notMem x2,
          card_image_of_injOn inj, card_erase_add_one hi]
      have dis : Disjoint (B'.filter (F.Adj w)) T := by
        refine disjoint_left.2 fun v hv hvT => ?_
        have hvB := (mem_filter.1 hv).1
        rcases mem_insert.1 hvT with e | hvT
        · exact xB (e ▸ hvB)
        rcases mem_insert.1 hvT with e | hvT
        · exact v0B (e ▸ hvB)
        · obtain ⟨j, hj, e⟩ := mem_image.1 hvT
          exact disj j (mem_of_mem_erase hj) v (e ▸ hf j hj) (mem_of_mem_erase hvB)
      have sub : B'.filter (F.Adj w) ∪ T ⊆ Y.filter (F.Adj w) := by
        intro v hv
        rcases mem_union.1 hv with hv | hv
        · obtain ⟨h1, h2⟩ := mem_filter.1 hv
          exact mem_filter.2 ⟨(mem_bk.1 (mem_of_mem_erase h1)).1, h2⟩
        rcases mem_insert.1 hv with e | hv
        · exact mem_filter.2 ⟨e ▸ (mem_cls.1 hx).1, e ▸ xw.symm⟩
        rcases mem_insert.1 hv with e | hv
        · exact mem_filter.2 ⟨e ▸ v0Y, e ▸ wv0⟩
        · obtain ⟨j, hj, e⟩ := mem_image.1 hv
          exact mem_filter.2 ⟨(mem_cls.1 (e ▸ hf j hj)).1, e ▸ hfadj j hj⟩
      have := card_le_card sub
      rw [card_union_of_disjoint dis, Tc] at this
      exact this
    have wdeg' : deg F ((insert x B').erase w) w < q := by
      have sub : ((insert x B').erase w).filter (F.Adj w) ⊆ insert x (B'.filter (F.Adj w)) := by
        intro v hv
        obtain ⟨h1, h2⟩ := mem_filter.1 hv
        rcases mem_insert.1 (mem_of_mem_erase h1) with e | h1
        · exact mem_insert.2 (Or.inl e)
        · exact mem_insert_of_mem (mem_filter.2 ⟨h1, h2⟩)
      have := (card_le_card sub).trans (card_insert_le _ _)
      have := hnorm w wB
      unfold deg at wdeg this ⊢
      omega
    obtain ⟨d2, n2, ov⟩ := insert_free hd1 (notMem_erase w _) wdeg'
    rw [insert_erase (mem_insert_of_mem wB')] at ov
    exact ⟨d2, n2, ov⟩

end CliqueFactors.Three

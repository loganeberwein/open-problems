import CliqueFactors.Three.Cut

/-!
# Three deficient vertices: the exchanges at a blocked class

Section 2.4(b) of `notes/T3-ALL-M-PROOF.md`. Here `i` is the blocked class `u` of the file, `u` is
its outlet vertex, and `y` is a vertex outside the accessible classes whose only neighbour in `i`
is `z`.
-/

namespace CliqueFactors.Three

open Finset Relation CliqueFactors
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {c : α → ℕ} {m k x0 : ℕ}

/-- **2.4(b).** `z` misses the class `W`, the vertex `v` of `W` misses `i`, and `y` is not adjacent
to `v`. Then `y` and `v` enter `i`, `z` moves to `W`, and the outlet vertex starts a shift. -/
theorem Rt.swap2 (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q i W X : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) (hi : i ∈ Ac F Y Z c m) (hW : W ∈ Ac F Y Z c m)
    (hWi : W ≠ i) {y z u v : α} {d : α → ℕ} (hy : y ∈ Bk Y c (Ac F Y Z c m))
    (hz : z ∈ cls Y c i) (s : ∀ w ∈ cls Y c i, F.Adj y w → w = z)
    (hv : v ∈ cls Y c W) (hzW : ∀ w ∈ cls Y c W, ¬ F.Adj z w)
    (hvi : ∀ w ∈ cls Y c i, ¬ F.Adj v w) (hyv : ¬ F.Adj y v)
    (hu : u ∈ cls Y c i) (huz : u ≠ z)
    (hX : ReflTransGen (fun a b => Rf F Y Z c m a b ∧ a ∉ ({i, W} : Finset ℕ) ∧
      b ∉ ({i, W} : Finset ℕ)) X m)
    (hmiss : (X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w))
    (hd : Equit F ((Bk Y c (Ac F Y Z c m)).erase y) q k d) : False := by
  set A := Ac F Y Z c m with hA
  set B := Bk Y c A with hB
  have col : ∀ {j a}, a ∈ cls Y c j → c a = j := fun ha => (mem_cls.1 ha).2
  have inY : ∀ {j a}, a ∈ cls Y c j → a ∈ Y := fun ha => (mem_cls.1 ha).1
  have yY : y ∈ Y := (mem_bk.1 hy).1
  have yA : c y ∉ A := (mem_bk.1 hy).2
  have notB : ∀ {j a}, j ∈ A → a ∈ cls Y c j → a ∉ B := fun hj ha haB =>
    (mem_bk.1 haB).2 (col ha ▸ hj)
  have vi : v ≠ z := fun e => hWi ((col hv).symm.trans (e ▸ col hz))
  have vu : v ≠ u := fun e => hWi ((col hv).symm.trans (e ▸ col hu))
  have vy : v ≠ y := fun e => yA (e ▸ (col hv).symm ▸ hW)
  have zy : z ≠ y := fun e => yA (e ▸ (col hz).symm ▸ hi)
  have uy : u ≠ y := fun e => yA (e ▸ (col hu).symm ▸ hi)
  set Ii := insert y (insert v (((cls Y c i).erase z).erase u)) with hIi
  set IW := insert z ((cls Y c W).erase v) with hIW
  set I : ℕ → Finset α := fun j => if j = i then Ii else if j = W then IW else cls Y c j with hI
  have Iie : I i = Ii := if_pos rfl
  have IWe : I W = IW := by simp only [hI, if_neg hWi, if_true]
  have Io : ∀ j, j ≠ i → j ≠ W → I j = cls Y c j := fun j h1 h2 => by
    simp only [hI, if_neg h1, if_neg h2]
  -- where the vertices of the new classes come from
  have memI : ∀ j a, a ∈ I j → (j = i ∧ (a = y ∨ a = v ∨ (a ≠ z ∧ a ≠ u ∧ a ∈ cls Y c i))) ∨
      (j = W ∧ j ≠ i ∧ (a = z ∨ (a ≠ v ∧ a ∈ cls Y c W))) ∨
      (j ≠ i ∧ j ≠ W ∧ a ∈ cls Y c j) := by
    intro j a ha
    by_cases h1 : j = i
    · rw [h1, Iie, hIi] at ha
      simp only [mem_insert, mem_erase] at ha
      refine Or.inl ⟨h1, ?_⟩
      tauto
    by_cases h2 : j = W
    · rw [h2, IWe, hIW] at ha
      simp only [mem_insert, mem_erase] at ha
      exact Or.inr (Or.inl ⟨h2, h1, ha⟩)
    rw [Io j h1 h2] at ha
    exact Or.inr (Or.inr ⟨h1, h2, ha⟩)
  -- the class of origin
  have origin : ∀ j a, a ∈ I j → (a = y ∧ j = i) ∨ (a = v ∧ j = i) ∨ (a = z ∧ j = W) ∨
      (a ≠ z ∧ a ≠ v ∧ a ∈ cls Y c j) := by
    intro j a ha
    rcases memI j a ha with ⟨h1, ha⟩ | ⟨h1, -, ha⟩ | ⟨h1, h2, ha⟩
    · rcases ha with ha | ha | ⟨n1, -, ha⟩
      · exact Or.inl ⟨ha, h1⟩
      · exact Or.inr (Or.inl ⟨ha, h1⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨n1, fun e => ?_, h1 ▸ ha⟩))
        exact hWi ((col hv).symm.trans (e ▸ col ha))
    · rcases ha with ha | ⟨n1, ha⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ha, h1⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨fun e => ?_, n1, h1 ▸ ha⟩))
        exact hWi ((col ha).symm.trans (e ▸ col hz))
    · exact Or.inr (Or.inr (Or.inr ⟨fun e => h1 ((col ha).symm.trans (e ▸ col hz)),
        fun e => h2 ((col ha).symm.trans (e ▸ col hv)), ha⟩))
  refine h.moveN hno (q := q) (u := u) (R := B.erase y) (I := I) (d := d) (X := X) hq {i, W}
    ?_ ?_ ?_ ?_ ?_ ?_ (inY hu) hX hmiss hd
  · intro j _ hjN
    rw [mem_insert, mem_singleton, not_or] at hjN
    exact Io j hjN.1 hjN.2
  · intro a
    constructor
    · rintro (ha | ⟨j, hj, ha⟩)
      · obtain ⟨_, haB⟩ := mem_erase.1 ha
        exact mem_erase.2 ⟨fun e => notB hi hu (e ▸ haB), (mem_bk.1 haB).1⟩
      · rcases memI j a ha with ⟨_, ha⟩ | ⟨_, _, ha⟩ | ⟨h1, _, ha⟩
        · rcases ha with ha | ha | ⟨_, n2, ha⟩
          · exact mem_erase.2 ⟨ha ▸ uy.symm, ha ▸ yY⟩
          · exact mem_erase.2 ⟨ha ▸ vu, ha ▸ inY hv⟩
          · exact mem_erase.2 ⟨n2, inY ha⟩
        · rcases ha with ha | ⟨_, ha⟩
          · exact mem_erase.2 ⟨ha ▸ huz.symm, ha ▸ inY hz⟩
          · refine mem_erase.2 ⟨fun e => ?_, inY ha⟩
            exact hWi ((col ha).symm.trans (e ▸ col hu))
        · exact mem_erase.2 ⟨fun e => h1 ((col ha).symm.trans (e ▸ col hu)), inY ha⟩
    · intro ha
      obtain ⟨au, aY⟩ := mem_erase.1 ha
      by_cases ay : a = y
      · exact Or.inr ⟨i, hi, by rw [Iie, hIi, ay]; exact mem_insert_self _ _⟩
      by_cases av : a = v
      · exact Or.inr ⟨i, hi, by
          rw [Iie, hIi, av]; exact mem_insert_of_mem (mem_insert_self _ _)⟩
      by_cases az : a = z
      · exact Or.inr ⟨W, hW, by rw [IWe, hIW, az]; exact mem_insert_self _ _⟩
      by_cases aA : c a ∈ A
      · have ac : a ∈ cls Y c (c a) := mem_cls.2 ⟨aY, rfl⟩
        refine Or.inr ⟨c a, aA, ?_⟩
        by_cases h1 : c a = i
        · rw [h1, Iie, hIi]
          exact mem_insert_of_mem (mem_insert_of_mem
            (mem_erase.2 ⟨au, mem_erase.2 ⟨az, h1 ▸ ac⟩⟩))
        by_cases h2 : c a = W
        · rw [h2, IWe, hIW]
          exact mem_insert_of_mem (mem_erase.2 ⟨av, h2 ▸ ac⟩)
        rwa [Io _ h1 h2]
      · exact Or.inl (mem_erase.2 ⟨ay, mem_bk.2 ⟨aY, aA⟩⟩)
  · intro j hj a ha haR
    obtain ⟨ay, haB⟩ := mem_erase.1 haR
    rcases origin j a ha with h' | h' | h' | h'
    · exact ay h'.1
    · exact notB hW hv (h'.1 ▸ haB)
    · exact notB hi hz (h'.1 ▸ haB)
    · exact notB hj h'.2.2 haB
  · intro a ha b hb w hwa hwb
    have yn : ∀ j ∈ A, y ∉ cls Y c j := fun j hj hyj => yA ((col hyj).symm ▸ hj)
    rcases origin a w hwa with p | p | p | p <;> rcases origin b w hwb with r | r | r | r
    · exact p.2.trans r.2.symm
    · exact p.2.trans r.2.symm
    · exact absurd (r.1.symm.trans p.1) zy
    · exact absurd (p.1 ▸ r.2.2) (yn b hb)
    · exact p.2.trans r.2.symm
    · exact p.2.trans r.2.symm
    · exact absurd (p.1.symm.trans r.1) vi
    · exact absurd p.1 r.2.1
    · exact absurd (p.1.symm.trans r.1) zy
    · exact absurd (r.1.symm.trans p.1) vi
    · exact p.2.trans r.2.symm
    · exact absurd p.1 r.1
    · exact absurd (r.1 ▸ p.2.2) (yn a ha)
    · exact absurd r.1 p.2.1
    · exact absurd r.1 p.1
    · exact (col p.2.2).symm.trans (col r.2.2)
  · intro j _ a ha b hb hab
    by_cases h1 : j = i
    · rw [h1, Iie, hIi] at ha hb
      have nbr : ∀ w ∈ ((cls Y c i).erase z).erase u, ¬ F.Adj y w ∧ ¬ F.Adj v w ∧
          w ∈ cls Y c i := fun w hw => by
        obtain ⟨_, hw⟩ := mem_erase.1 hw
        obtain ⟨wz, hw⟩ := mem_erase.1 hw
        exact ⟨fun e => wz (s w hw e), hvi w hw, hw⟩
      rcases mem_insert.1 ha with pa | pa
      · rcases mem_insert.1 hb with pb | pb
        · exact hab.ne (pa.trans pb.symm)
        rcases mem_insert.1 pb with pb | pb
        · exact hyv (pa ▸ pb ▸ hab)
        · exact (nbr b pb).1 (pa ▸ hab)
      rcases mem_insert.1 pa with pa | pa
      · rcases mem_insert.1 hb with pb | pb
        · exact hyv (pa ▸ pb ▸ hab.symm)
        rcases mem_insert.1 pb with pb | pb
        · exact hab.ne (pa.trans pb.symm)
        · exact (nbr b pb).2.1 (pa ▸ hab)
      · rcases mem_insert.1 hb with pb | pb
        · exact (nbr a pa).1 (pb ▸ hab.symm)
        rcases mem_insert.1 pb with pb | pb
        · exact (nbr a pa).2.1 (pb ▸ hab.symm)
        · exact h.indep i a (nbr a pa).2.2 b (nbr b pb).2.2 hab
    by_cases h2 : j = W
    · rw [h2, IWe, hIW] at ha hb
      rcases mem_insert.1 ha with pa | pa <;> rcases mem_insert.1 hb with pb | pb
      · exact hab.ne (pa.trans pb.symm)
      · exact hzW b (mem_of_mem_erase pb) (pa ▸ hab)
      · exact hzW a (mem_of_mem_erase pa) (pb ▸ hab.symm)
      · exact h.indep W a (mem_of_mem_erase pa) b (mem_of_mem_erase pb) hab
    rw [Io j h1 h2] at ha hb
    exact h.indep j a ha b hb hab
  · intro j hj
    by_cases h1 : j = i
    · rw [h1, Iie, hIi]
      have e1 : u ∈ (cls Y c i).erase z := mem_erase.2 ⟨huz, hu⟩
      have v0 : v ∉ ((cls Y c i).erase z).erase u := fun hm =>
        hWi ((col hv).symm.trans (col (mem_of_mem_erase (mem_of_mem_erase hm))))
      have y0 : y ∉ insert v (((cls Y c i).erase z).erase u) := fun hm => by
        rcases mem_insert.1 hm with e | hm
        · exact vy e.symm
        · exact yA ((col (mem_of_mem_erase (mem_of_mem_erase hm))).symm ▸ hi)
      rw [card_insert_of_notMem y0, card_insert_of_notMem v0, card_erase_add_one e1,
        card_erase_add_one hz]
      exact h.card_ac hno hi
    by_cases h2 : j = W
    · rw [h2, IWe, hIW]
      have z0 : z ∉ (cls Y c W).erase v := fun hm =>
        hWi ((col (mem_of_mem_erase hm)).symm.trans (col hz))
      rw [card_insert_of_notMem z0, card_erase_add_one hv]
      exact h.card_ac hno hW
    rw [Io j h1 h2]
    exact h.card_ac hno hj

/-- **2.4(b), the chain.** `z` misses `W2`, the vertex `v2` of `W2` misses `W3`, the vertex `v3`
of `W3` misses `i`, and `y` is not adjacent to `v3`. -/
theorem Rt.swap3 (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q i W2 W3 X : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) (hi : i ∈ Ac F Y Z c m) (hW2 : W2 ∈ Ac F Y Z c m)
    (hW3 : W3 ∈ Ac F Y Z c m) (h2i : W2 ≠ i) (h3i : W3 ≠ i) (h32 : W3 ≠ W2)
    {y z u v2 v3 : α} {d : α → ℕ} (hy : y ∈ Bk Y c (Ac F Y Z c m))
    (hz : z ∈ cls Y c i) (s : ∀ w ∈ cls Y c i, F.Adj y w → w = z)
    (hv2 : v2 ∈ cls Y c W2) (hv3 : v3 ∈ cls Y c W3)
    (hzW : ∀ w ∈ cls Y c W2, ¬ F.Adj z w) (h2W : ∀ w ∈ cls Y c W3, ¬ F.Adj v2 w)
    (hvi : ∀ w ∈ cls Y c i, ¬ F.Adj v3 w) (hyv : ¬ F.Adj y v3)
    (hu : u ∈ cls Y c i) (huz : u ≠ z)
    (hX : ReflTransGen (fun a b => Rf F Y Z c m a b ∧ a ∉ ({i, W2, W3} : Finset ℕ) ∧
      b ∉ ({i, W2, W3} : Finset ℕ)) X m)
    (hmiss : (X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w))
    (hd : Equit F ((Bk Y c (Ac F Y Z c m)).erase y) q k d) : False := by
  set A := Ac F Y Z c m with hA
  set B := Bk Y c A with hB
  have col : ∀ {j a}, a ∈ cls Y c j → c a = j := fun ha => (mem_cls.1 ha).2
  have inY : ∀ {j a}, a ∈ cls Y c j → a ∈ Y := fun ha => (mem_cls.1 ha).1
  have yY : y ∈ Y := (mem_bk.1 hy).1
  have yA : c y ∉ A := (mem_bk.1 hy).2
  have notB : ∀ {j a}, j ∈ A → a ∈ cls Y c j → a ∉ B := fun hj ha haB =>
    (mem_bk.1 haB).2 (col ha ▸ hj)
  -- vertices of different classes differ
  have ne : ∀ {j j' a a'}, a ∈ cls Y c j → a' ∈ cls Y c j' → j ≠ j' → a ≠ a' :=
    fun ha ha' hj e => hj ((col ha).symm.trans (e ▸ col ha'))
  have yn : ∀ {j a}, j ∈ A → a ∈ cls Y c j → a ≠ y := fun hj ha e =>
    yA (e ▸ (col ha).symm ▸ hj)
  set Ii := insert y (insert v3 (((cls Y c i).erase z).erase u)) with hIi
  set I2 := insert z ((cls Y c W2).erase v2) with hI2
  set I3 := insert v2 ((cls Y c W3).erase v3) with hI3
  set I : ℕ → Finset α := fun j => if j = i then Ii else if j = W2 then I2 else
    if j = W3 then I3 else cls Y c j with hI
  have Iie : I i = Ii := if_pos rfl
  have I2e : I W2 = I2 := by simp only [hI, if_neg h2i, if_true]
  have I3e : I W3 = I3 := by simp only [hI, if_neg h3i, if_neg h32, if_true]
  have Io : ∀ j, j ≠ i → j ≠ W2 → j ≠ W3 → I j = cls Y c j := fun j a b e => by
    simp only [hI, if_neg a, if_neg b, if_neg e]
  have memI : ∀ j a, a ∈ I j → (j = i ∧ (a = y ∨ a = v3 ∨ (a ≠ z ∧ a ≠ u ∧ a ∈ cls Y c i))) ∨
      (j = W2 ∧ (a = z ∨ (a ≠ v2 ∧ a ∈ cls Y c W2))) ∨
      (j = W3 ∧ (a = v2 ∨ (a ≠ v3 ∧ a ∈ cls Y c W3))) ∨
      (j ≠ i ∧ j ≠ W2 ∧ j ≠ W3 ∧ a ∈ cls Y c j) := by
    intro j a ha
    by_cases p : j = i
    · rw [p, Iie, hIi] at ha
      simp only [mem_insert, mem_erase] at ha
      refine Or.inl ⟨p, ?_⟩
      tauto
    by_cases p2 : j = W2
    · rw [p2, I2e, hI2] at ha
      simp only [mem_insert, mem_erase] at ha
      exact Or.inr (Or.inl ⟨p2, ha⟩)
    by_cases p3 : j = W3
    · rw [p3, I3e, hI3] at ha
      simp only [mem_insert, mem_erase] at ha
      exact Or.inr (Or.inr (Or.inl ⟨p3, ha⟩))
    rw [Io j p p2 p3] at ha
    exact Or.inr (Or.inr (Or.inr ⟨p, p2, p3, ha⟩))
  -- the class of origin
  have origin : ∀ j a, a ∈ I j → (a = y ∧ j = i) ∨ (a = v3 ∧ j = i) ∨ (a = z ∧ j = W2) ∨
      (a = v2 ∧ j = W3) ∨ (a ≠ z ∧ a ≠ v2 ∧ a ≠ v3 ∧ a ∈ cls Y c j) := by
    intro j a ha
    rcases memI j a ha with ⟨p, ha⟩ | ⟨p, ha⟩ | ⟨p, ha⟩ | ⟨p, p2, p3, ha⟩
    · rcases ha with ha | ha | ⟨n, -, ha⟩
      · exact Or.inl ⟨ha, p⟩
      · exact Or.inr (Or.inl ⟨ha, p⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, ne ha hv2 h2i.symm, ne ha hv3 h3i.symm, p ▸ ha⟩)))
    · rcases ha with ha | ⟨n, ha⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ha, p⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ne ha hz h2i, n, ne ha hv3 h32.symm, p ▸ ha⟩)))
    · rcases ha with ha | ⟨n, ha⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, p⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ne ha hz h3i, ne ha hv2 h32, n, p ▸ ha⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ne ha hz p, ne ha hv2 p2, ne ha hv3 p3, ha⟩)))
  refine h.moveN hno (q := q) (u := u) (R := B.erase y) (I := I) (d := d) (X := X) hq {i, W2, W3}
    ?_ ?_ ?_ ?_ ?_ ?_ (inY hu) hX hmiss hd
  · intro j _ hjN
    simp only [mem_insert, mem_singleton, not_or] at hjN
    exact Io j hjN.1 hjN.2.1 hjN.2.2
  · intro a
    constructor
    · rintro (ha | ⟨j, hj, ha⟩)
      · obtain ⟨_, haB⟩ := mem_erase.1 ha
        exact mem_erase.2 ⟨fun e => notB hi hu (e ▸ haB), (mem_bk.1 haB).1⟩
      · rcases memI j a ha with ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨p, _, _, ha⟩
        · rcases ha with ha | ha | ⟨_, n, ha⟩
          · exact mem_erase.2 ⟨ha ▸ (yn hi hu).symm, ha ▸ yY⟩
          · exact mem_erase.2 ⟨ha ▸ ne hv3 hu h3i, ha ▸ inY hv3⟩
          · exact mem_erase.2 ⟨n, inY ha⟩
        · rcases ha with ha | ⟨_, ha⟩
          · exact mem_erase.2 ⟨ha ▸ huz.symm, ha ▸ inY hz⟩
          · exact mem_erase.2 ⟨ne ha hu h2i, inY ha⟩
        · rcases ha with ha | ⟨_, ha⟩
          · exact mem_erase.2 ⟨ha ▸ ne hv2 hu h2i, ha ▸ inY hv2⟩
          · exact mem_erase.2 ⟨ne ha hu h3i, inY ha⟩
        · exact mem_erase.2 ⟨ne ha hu p, inY ha⟩
    · intro ha
      obtain ⟨au, aY⟩ := mem_erase.1 ha
      by_cases ay : a = y
      · exact Or.inr ⟨i, hi, by rw [Iie, hIi, ay]; exact mem_insert_self _ _⟩
      by_cases a3 : a = v3
      · exact Or.inr ⟨i, hi, by
          rw [Iie, hIi, a3]; exact mem_insert_of_mem (mem_insert_self _ _)⟩
      by_cases az : a = z
      · exact Or.inr ⟨W2, hW2, by rw [I2e, hI2, az]; exact mem_insert_self _ _⟩
      by_cases a2 : a = v2
      · exact Or.inr ⟨W3, hW3, by rw [I3e, hI3, a2]; exact mem_insert_self _ _⟩
      by_cases aA : c a ∈ A
      · have ac : a ∈ cls Y c (c a) := mem_cls.2 ⟨aY, rfl⟩
        refine Or.inr ⟨c a, aA, ?_⟩
        by_cases p : c a = i
        · rw [p, Iie, hIi]
          exact mem_insert_of_mem (mem_insert_of_mem
            (mem_erase.2 ⟨au, mem_erase.2 ⟨az, p ▸ ac⟩⟩))
        by_cases p2 : c a = W2
        · rw [p2, I2e, hI2]
          exact mem_insert_of_mem (mem_erase.2 ⟨a2, p2 ▸ ac⟩)
        by_cases p3 : c a = W3
        · rw [p3, I3e, hI3]
          exact mem_insert_of_mem (mem_erase.2 ⟨a3, p3 ▸ ac⟩)
        rwa [Io _ p p2 p3]
      · exact Or.inl (mem_erase.2 ⟨ay, mem_bk.2 ⟨aY, aA⟩⟩)
  · intro j hj a ha haR
    obtain ⟨ay, haB⟩ := mem_erase.1 haR
    rcases origin j a ha with p | p | p | p | p
    · exact ay p.1
    · exact notB hW3 hv3 (p.1 ▸ haB)
    · exact notB hi hz (p.1 ▸ haB)
    · exact notB hW2 hv2 (p.1 ▸ haB)
    · exact notB hj p.2.2.2 haB
  · intro a ha b hb w hwa hwb
    have v32 : v3 ≠ v2 := ne hv3 hv2 h32
    have v3z : v3 ≠ z := ne hv3 hz h3i
    have v2z : v2 ≠ z := ne hv2 hz h2i
    have zy : z ≠ y := yn hi hz
    have v2y : v2 ≠ y := yn hW2 hv2
    have v3y : v3 ≠ y := yn hW3 hv3
    rcases origin a w hwa with p | p | p | p | p <;>
      rcases origin b w hwb with r | r | r | r | r
    · exact p.2.trans r.2.symm
    · exact p.2.trans r.2.symm
    · exact absurd (r.1.symm.trans p.1) zy
    · exact absurd (r.1.symm.trans p.1) v2y
    · exact absurd p.1 (yn hb r.2.2.2)
    · exact p.2.trans r.2.symm
    · exact p.2.trans r.2.symm
    · exact absurd (p.1.symm.trans r.1) v3z
    · exact absurd (p.1.symm.trans r.1) v32
    · exact absurd p.1 r.2.2.1
    · exact absurd (p.1.symm.trans r.1) zy
    · exact absurd (r.1.symm.trans p.1) v3z
    · exact p.2.trans r.2.symm
    · exact absurd (r.1.symm.trans p.1) v2z
    · exact absurd p.1 r.1
    · exact absurd (p.1.symm.trans r.1) v2y
    · exact absurd (r.1.symm.trans p.1) v32
    · exact absurd (p.1.symm.trans r.1) v2z
    · exact p.2.trans r.2.symm
    · exact absurd p.1 r.2.1
    · exact absurd r.1 (yn ha p.2.2.2)
    · exact absurd r.1 p.2.2.1
    · exact absurd r.1 p.1
    · exact absurd r.1 p.2.1
    · exact (col p.2.2.2).symm.trans (col r.2.2.2)
  · intro j _ a ha b hb hab
    by_cases p : j = i
    · rw [p, Iie, hIi] at ha hb
      have nbr : ∀ w ∈ ((cls Y c i).erase z).erase u, ¬ F.Adj y w ∧ ¬ F.Adj v3 w ∧
          w ∈ cls Y c i := fun w hw => by
        obtain ⟨_, hw⟩ := mem_erase.1 hw
        obtain ⟨wz, hw⟩ := mem_erase.1 hw
        exact ⟨fun e => wz (s w hw e), hvi w hw, hw⟩
      rcases mem_insert.1 ha with pa | pa
      · rcases mem_insert.1 hb with pb | pb
        · exact hab.ne (pa.trans pb.symm)
        rcases mem_insert.1 pb with pb | pb
        · exact hyv (pa ▸ pb ▸ hab)
        · exact (nbr b pb).1 (pa ▸ hab)
      rcases mem_insert.1 pa with pa | pa
      · rcases mem_insert.1 hb with pb | pb
        · exact hyv (pa ▸ pb ▸ hab.symm)
        rcases mem_insert.1 pb with pb | pb
        · exact hab.ne (pa.trans pb.symm)
        · exact (nbr b pb).2.1 (pa ▸ hab)
      · rcases mem_insert.1 hb with pb | pb
        · exact (nbr a pa).1 (pb ▸ hab.symm)
        rcases mem_insert.1 pb with pb | pb
        · exact (nbr a pa).2.1 (pb ▸ hab.symm)
        · exact h.indep i a (nbr a pa).2.2 b (nbr b pb).2.2 hab
    -- a class that loses one vertex and gains one that misses it
    have swapped : ∀ {j : ℕ} {g o : α}, (∀ w ∈ cls Y c j, ¬ F.Adj g w) →
        ∀ a ∈ insert g ((cls Y c j).erase o), ∀ b ∈ insert g ((cls Y c j).erase o),
          F.Adj a b → False := by
      intro j g o hg a ha b hb hab
      rcases mem_insert.1 ha with pa | pa <;> rcases mem_insert.1 hb with pb | pb
      · exact hab.ne (pa.trans pb.symm)
      · exact hg b (mem_of_mem_erase pb) (pa ▸ hab)
      · exact hg a (mem_of_mem_erase pa) (pb ▸ hab.symm)
      · exact h.indep j a (mem_of_mem_erase pa) b (mem_of_mem_erase pb) hab
    by_cases p2 : j = W2
    · rw [p2, I2e, hI2] at ha hb
      exact swapped hzW a ha b hb hab
    by_cases p3 : j = W3
    · rw [p3, I3e, hI3] at ha hb
      exact swapped h2W a ha b hb hab
    rw [Io j p p2 p3] at ha hb
    exact h.indep j a ha b hb hab
  · intro j hj
    by_cases p : j = i
    · rw [p, Iie, hIi]
      have e1 : u ∈ (cls Y c i).erase z := mem_erase.2 ⟨huz, hu⟩
      have v0 : v3 ∉ ((cls Y c i).erase z).erase u := fun hm =>
        ne (mem_of_mem_erase (mem_of_mem_erase hm)) hv3 h3i.symm rfl
      have y0 : y ∉ insert v3 (((cls Y c i).erase z).erase u) := fun hm => by
        rcases mem_insert.1 hm with e | hm
        · exact yn hW3 hv3 e.symm
        · exact yn hi (mem_of_mem_erase (mem_of_mem_erase hm)) rfl
      rw [card_insert_of_notMem y0, card_insert_of_notMem v0, card_erase_add_one e1,
        card_erase_add_one hz]
      exact h.card_ac hno hi
    by_cases p2 : j = W2
    · rw [p2, I2e, hI2]
      have z0 : z ∉ (cls Y c W2).erase v2 := fun hm => ne (mem_of_mem_erase hm) hz h2i rfl
      rw [card_insert_of_notMem z0, card_erase_add_one hv2]
      exact h.card_ac hno hW2
    by_cases p3 : j = W3
    · rw [p3, I3e, hI3]
      have z0 : v2 ∉ (cls Y c W3).erase v3 := fun hm => ne (mem_of_mem_erase hm) hv2 h32 rfl
      rw [card_insert_of_notMem z0, card_erase_add_one hv3]
      exact h.card_ac hno hW3
    rw [Io j p p2 p3]
    exact h.card_ac hno hj

end CliqueFactors.Three

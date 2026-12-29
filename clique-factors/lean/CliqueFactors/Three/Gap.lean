import CliqueFactors.Three.Clean

/-!
# Three deficient vertices: the gap of the clean case

The case `q = t + 1`, `|M| = 3` of section 2.1 of `notes/T3-ALL-M-PROOF.md`. No maximality of the
state is used.
-/

namespace CliqueFactors.Three

open Finset Relation CliqueFactors
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {c : α → ℕ} {m k x0 : ℕ}

/-- the neighbours of `v` outside the accessible classes and inside them add up to at most the
degree of `v` -/
theorem nbr_split (v : α) {J : Finset ℕ} (hJ : J ⊆ Ac F Y Z c m) (g : ℕ → ℕ)
    (hg : ∀ j ∈ J, g j ≤ ((cls Y c j).filter (F.Adj v)).card) :
    deg F (Bk Y c (Ac F Y Z c m)) v + ∑ j ∈ J, g j ≤ deg F Y v := by
  set A := Ac F Y Z c m with hA
  set B := Bk Y c A with hB
  have dis : (J : Set ℕ).PairwiseDisjoint fun j => (cls Y c j).filter (F.Adj v) := by
    intro a _ b _ hab
    refine disjoint_left.2 fun w hwa hwb => hab ?_
    exact (mem_cls.1 (mem_filter.1 hwa).1).2.symm.trans (mem_cls.1 (mem_filter.1 hwb).1).2
  have dB : Disjoint (B.filter (F.Adj v)) (J.biUnion fun j => (cls Y c j).filter (F.Adj v)) := by
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨j, hj, hwj⟩ := mem_biUnion.1 hw'
    exact (mem_bk.1 (mem_filter.1 hw).1).2 ((mem_cls.1 (mem_filter.1 hwj).1).2 ▸ hJ hj)
  have sub : B.filter (F.Adj v) ∪ J.biUnion (fun j => (cls Y c j).filter (F.Adj v)) ⊆
      Y.filter (F.Adj v) := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · exact mem_filter.2 ⟨(mem_bk.1 (mem_filter.1 hw).1).1, (mem_filter.1 hw).2⟩
    · obtain ⟨j, _, hwj⟩ := mem_biUnion.1 hw
      exact mem_filter.2 ⟨(mem_cls.1 (mem_filter.1 hwj).1).1, (mem_filter.1 hwj).2⟩
  have := card_le_card sub
  rw [card_union_of_disjoint dB, card_biUnion dis] at this
  have := Nat.add_le_add_left (sum_le_sum hg) (B.filter (F.Adj v)).card
  unfold deg
  omega

/-- **The shift with several changed classes.** Replace the classes of `N` by independent sets of
the same sizes, move a further vertex `u` along a path that avoids `N`, and colour what is left. -/
theorem Rt.moveN (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q X : ℕ}
    (hq : q + (Ac F Y Z c m).card = m) {u : α} {R : Finset α} {I : ℕ → Finset α} {d : α → ℕ}
    (N : Finset ℕ) (hIN : ∀ j ∈ Ac F Y Z c m, j ∉ N → I j = cls Y c j)
    (hcov : ∀ v, (v ∈ R ∨ ∃ j ∈ Ac F Y Z c m, v ∈ I j) ↔ v ∈ Y.erase u)
    (hdR : ∀ j ∈ Ac F Y Z c m, ∀ v ∈ I j, v ∉ R)
    (hdI : ∀ a ∈ Ac F Y Z c m, ∀ b ∈ Ac F Y Z c m, ∀ v ∈ I a, v ∈ I b → a = b)
    (hind : ∀ j ∈ Ac F Y Z c m, ∀ a ∈ I j, ∀ b ∈ I j, ¬ F.Adj a b)
    (hcard : ∀ j ∈ Ac F Y Z c m, (I j).card = k) (hu : u ∈ Y)
    (hX : ReflTransGen (fun a b => Rf F Y Z c m a b ∧ a ∉ N ∧ b ∉ N) X m)
    (hmiss : (X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w))
    (hd : Equit F R q k d) : False := by
  set A := Ac F Y Z c m with hA
  have uR : u ∉ R := fun hm => (mem_erase.1 ((hcov u).1 (Or.inl hm))).1 rfl
  have uI : ∀ j ∈ A, u ∉ I j := fun j hj hm =>
    (mem_erase.1 ((hcov u).1 (Or.inr ⟨j, hj, hm⟩))).1 rfl
  rcases hmiss with ⟨-, huZ⟩ | ⟨hXm, huX⟩
  · obtain ⟨c', e, h1, h2, h3, h4, _, h6, h7⟩ := rebuild (F := F) (W := Y.erase u) (m := m)
      (J := A) (q := q) (Y := R) (I := I) (d := d) ac_subset hq hcov hdR hdI hind hd.2.1 hd.1
    refine hno ⟨u, huZ, c', h3, h4, fun t ht => ?_⟩
    by_cases htA : t ∈ A
    · rw [h6 t htA]; exact hcard t htA
    · obtain ⟨n, hn, rfl⟩ := h2 t ht htA
      rw [h7 n hn]; exact hd.2.2 n hn
  · have hXN : X ∉ N := by
      rcases ReflTransGen.cases_head hX with e' | ⟨b, hb, _⟩
      · omega
      · exact hb.2.1
    have hXA : X ∈ A := mem_ac.2 ⟨hXm, rtg_mono (fun _ _ h => h.1) hX⟩
    have IX : I X = cls Y c X := hIN X hXA hXN
    set I' : ℕ → Finset α := fun j => if j = X then insert u (I X) else I j with hI'
    have I'X : I' X = insert u (I X) := if_pos rfl
    have I'o : ∀ j, j ≠ X → I' j = I j := fun j hj => if_neg hj
    have memI : ∀ j ∈ A, ∀ v ∈ I' j, (j = X ∧ v = u) ∨ v ∈ I j := by
      intro j _ v hv
      by_cases hjX : j = X
      · rw [hjX, I'X] at hv
        rcases mem_insert.1 hv with hv | hv
        · exact Or.inl ⟨hjX, hv⟩
        · exact Or.inr (hjX ▸ hv)
      · rw [I'o j hjX] at hv; exact Or.inr hv
    obtain ⟨c', e, h1, h2, h3, h4, _, h6, h7⟩ := rebuild (F := F) (W := Y) (m := m)
      (J := A) (q := q) (Y := R) (I := I') (d := d) ac_subset hq
      (by
        intro v
        constructor
        · rintro (hv | ⟨j, hj, hv⟩)
          · exact mem_of_mem_erase ((hcov v).1 (Or.inl hv))
          · rcases memI j hj v hv with ⟨_, hv⟩ | hv
            · exact hv ▸ hu
            · exact mem_of_mem_erase ((hcov v).1 (Or.inr ⟨j, hj, hv⟩))
        · intro hvY
          by_cases hvu : v = u
          · exact Or.inr ⟨X, hXA, by rw [I'X, hvu]; exact mem_insert_self _ _⟩
          rcases (hcov v).2 (mem_erase.2 ⟨hvu, hvY⟩) with hv | ⟨j, hj, hv⟩
          · exact Or.inl hv
          · refine Or.inr ⟨j, hj, ?_⟩
            by_cases hjX : j = X
            · rw [hjX, I'X]; exact mem_insert_of_mem (hjX ▸ hv)
            · rwa [I'o j hjX])
      (by
        intro j hj v hv hvR
        rcases memI j hj v hv with ⟨_, hv⟩ | hv
        · exact uR (hv ▸ hvR)
        · exact hdR j hj v hv hvR)
      (by
        intro a ha b hb v hva hvb
        rcases memI a ha v hva with ⟨e1, h1⟩ | h1 <;> rcases memI b hb v hvb with ⟨e2, h2⟩ | h2
        · exact e1.trans e2.symm
        · exact absurd (h1 ▸ h2) (uI b hb)
        · exact absurd (h2 ▸ h1) (uI a ha)
        · exact hdI a ha b hb v h1 h2)
      (by
        intro j hj
        by_cases hjX : j = X
        · rw [hjX, I'X]
          intro a ha b hb hab
          rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
          · exact hab.ne (ha'.trans hb'.symm)
          · exact huX b (IX ▸ hb') (ha' ▸ hab)
          · exact huX a (IX ▸ ha') (hb' ▸ hab.symm)
          · exact hind X hXA a ha' b hb' hab
        · rw [I'o j hjX]; exact hind j hj)
      hd.2.1 hd.1
    have new : Rt F Y m k X c' := by
      refine ⟨h3, h4, hXm, fun t ht => ?_⟩
      by_cases htA : t ∈ A
      · rw [h6 t htA]
        by_cases htX : t = X
        · rw [htX, I'X, card_insert_of_notMem (uI X hXA), if_pos rfl, hcard X hXA]
        · rw [I'o t htX, if_neg htX, add_zero]; exact hcard t htA
      · obtain ⟨n, hn, rfl⟩ := h2 t ht htA
        rw [h7 n hn, if_neg (fun e' : e n = X => htA (e' ▸ hXA)), add_zero]
        exact hd.2.2 n hn
    have grow : ∀ j ∈ A, j ∉ N → cls Y c j ⊆ cls Y c' j := by
      intro j hj hjN
      rw [h6 j hj]
      by_cases hjX : j = X
      · rw [hjX, I'X, IX]; exact subset_insert _ _
      · rw [I'o j hjX, hIN j hj hjN]
    have path : ReflTransGen (Rf F Y Z c' m) X m := by
      obtain ⟨s, hs⟩ := RA.of_reach hX
      have : RA (Rf F Y Z c' m) m s X := hs.congr fun a _ b hb hbX hab => by
        obtain ⟨⟨ham, hab⟩, haN, hbN⟩ := hab
        have hbr : ReflTransGen (Rf F Y Z c m) b m :=
          rtg_mono (fun _ _ h => h.1) (hs.reach b hb)
        have haA : a ∈ A := mem_ac.2 ⟨ham, hbr.head ⟨ham, hab⟩⟩
        refine ⟨ham, ?_⟩
        rcases hab with ⟨hbm, w, hw, hwZ⟩ | ⟨hbm, harc⟩
        · exact Or.inl ⟨hbm, w, grow a haA haN hw, hwZ⟩
        · have hbA : b ∈ A := mem_ac.2 ⟨hbm, hbr⟩
          refine Or.inr ⟨hbm, arc_of_cls (grow a haA haN) ?_ harc⟩
          rw [h6 b hbA, I'o b hbX, hIN b hbA hbN]
      exact this.reach X this.start_mem
    exact hno (new.finish path)

/-- **2.1, the gap.** `D` has `q - 1` classes without the high vertices; `W2`, `W3` are two further
accessible classes and `U` is a third class or the root `m`, reaching the root while avoiding `D`,
`W2` and `W3`. Every vertex of `⋃ D` hits all the other classes. -/
theorem Rt.gap (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q : ℕ}
    (hq : q + (Ac F Y Z c m).card = m)
    (hB : (Bk Y c (Ac F Y Z c m)).card = q * k + 1) {x2 x3 : α}
    (hdeg : ∀ v ∈ Y, v ≠ x2 → v ≠ x3 → deg F Y v + (if v ∈ Z then 0 else 1) ≤ m)
    (h2 : x2 ∉ Bk Y c (Ac F Y Z c m)) (h3 : x3 ∉ Bk Y c (Ac F Y Z c m))
    {D : Finset ℕ} (hD : D ⊆ Ac F Y Z c m) (hDne : D.Nonempty) (hDq : D.card + 1 = q)
    (normal : ∀ i ∈ D, x2 ∉ cls Y c i ∧ x3 ∉ cls Y c i)
    {U W2 W3 : ℕ} (hW2 : W2 ∈ Ac F Y Z c m) (hW3 : W3 ∈ Ac F Y Z c m) (h23 : W2 ≠ W3)
    (hW2D : W2 ∉ D) (hW3D : W3 ∉ D) (hU : U = m ∨ U ∈ Ac F Y Z c m)
    (hUD : U ∉ D) (hU2 : U ≠ W2) (hU3 : U ≠ W3)
    (path : ReflTransGen
      (fun a b => Rf F Y Z c m a b ∧ a ∉ insert W2 (insert W3 D) ∧ b ∉ insert W2 (insert W3 D))
      U m)
    (hit : ∀ i ∈ D, ∀ z ∈ cls Y c i, ∀ j ∈ Ac F Y Z c m, j ∉ D → j ≠ U → j ≠ W2 → j ≠ W3 →
      ∃ w ∈ cls Y c j, F.Adj z w)
    (hitr : U ≠ m → ∀ i ∈ D, ∀ z ∈ cls Y c i, z ∉ Z)
    (avoid : ∀ i ∈ D, ∀ j ∈ Ac F Y Z c m, j ≠ i → ReflTransGen (Rav F Y Z c m i) j m) :
    False := by
  set A := Ac F Y Z c m with hA
  set B := Bk Y c A with hBdef
  obtain ⟨i, hiD⟩ := hDne
  have hiA := hD hiD
  set N := insert W2 (insert W3 D) with hN
  set T := N.erase i with hT
  set V := cls Y c i with hV
  have NA : N ⊆ A := insert_subset hW2 (insert_subset hW3 hD)
  have iN : i ∈ N := mem_insert_of_mem (mem_insert_of_mem hiD)
  have TA : T ⊆ A.erase i := fun j hj =>
    mem_erase.2 ⟨(mem_erase.1 hj).1, NA (mem_erase.1 hj).2⟩
  have Nc : N.card = q + 1 := by
    have a : W3 ∉ D := hW3D
    have b : W2 ∉ insert W3 D := fun hm => (mem_insert.1 hm).elim h23 hW2D
    rw [hN, card_insert_of_notMem b, card_insert_of_notMem a]; omega
  have Tc : T.card = q := by
    have := card_erase_add_one iN
    rw [← hT] at this; omega
  have UN : U ∉ N := by
    intro hm
    rcases mem_insert.1 hm with e | hm
    · exact hU2 e
    rcases mem_insert.1 hm with e | hm
    · exact hU3 e
    · exact hUD hm
  have q2 : 2 ≤ q := by
    have : 1 ≤ D.card := card_pos.2 ⟨i, hiD⟩
    omega
  have Vk : V.card = k := h.card_ac hno hiA
  have disj : ∀ j ∈ A, ∀ v ∈ cls Y c j, v ∉ B := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  have clsj : ∀ a b v, v ∈ cls Y c a → v ∈ cls Y c b → a = b := fun a b v ha hb =>
    (mem_cls.1 ha).2.symm.trans (mem_cls.1 hb).2
  have BY : ∀ v ∈ B, v ∈ Y := fun v hv => (mem_bk.1 hv).1
  have Bdeg : ∀ y ∈ B, deg F Y y + 1 ≤ m := fun y hy => by
    have := hdeg y (BY y hy) (fun e => h2 (e ▸ hy)) (fun e => h3 (e ▸ hy))
    rwa [if_neg (h.bk_notZ hy)] at this
  have one : ∀ v j, (∃ w ∈ cls Y c j, F.Adj v w) → 1 ≤ ((cls Y c j).filter (F.Adj v)).card :=
    fun v j ⟨w, hw, ha⟩ => card_pos.2 ⟨w, mem_filter.2 ⟨hw, ha⟩⟩
  have good : ∀ y ∈ B, ∃ d, Equit F (B.erase y) q k d := by
    intro y hy
    refine hs_all α q F (B.erase y) k ?_ fun v hv => ?_
    · rw [card_erase_of_mem hy, hB, Nat.mul_comm]; omega
    have hv' := mem_of_mem_erase hv
    have s := nbr_split (F := F) (Y := Y) (Z := Z) (c := c) (m := m) v (J := A) subset_rfl
      (fun _ => 1) fun j hj => one v j (h.hits hv' hj)
    rw [sum_const, smul_eq_mul, mul_one] at s
    replace s : deg F B v + A.card ≤ deg F Y v := s
    have := Bdeg v hv'
    have : deg F (B.erase y) v ≤ deg F B v :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  -- solo sets
  set S : α → Finset α := fun z => B.filter fun y => V.filter (fun v => F.Adj v y) = {z} with hS
  have solo : ∀ z y, y ∈ S z → y ∈ B ∧ z ∈ V ∧ F.Adj z y ∧ ∀ w ∈ V, F.Adj y w → w = z := by
    intro z y hy
    obtain ⟨hyB, e⟩ := mem_filter.1 hy
    have hz : z ∈ V.filter (fun v => F.Adj v y) := e ▸ mem_singleton_self z
    refine ⟨hyB, (mem_filter.1 hz).1, (mem_filter.1 hz).2, fun w hw ha => ?_⟩
    have : w ∈ V.filter (fun v => F.Adj v y) := mem_filter.2 ⟨hw, ha.symm⟩
    rw [e] at this
    exact mem_singleton.1 this
  have zdeg : ∀ z ∈ V, deg F Y z + (if z ∈ Z then 0 else 1) ≤ m := fun z hz =>
    hdeg z (mem_cls.1 hz).1 (fun e => (normal i hiD).1 (e ▸ hz))
      (fun e => (normal i hiD).2 (e ▸ hz))
  have solo_hits : ∀ z ∈ V, (S z).Nonempty → deg F B z ≤ q ∧ z ∉ Z ∧
      ∀ j ∈ A, j ≠ i → ∃ w ∈ cls Y c j, F.Adj z w := by
    rintro z hz ⟨y, hy⟩
    obtain ⟨hyB, _, _, s1⟩ := solo z y hy
    obtain ⟨d, hd⟩ := good y hyB
    have ex : ∀ X, ReflTransGen (Rav F Y Z c m i) X m →
        (X = m ∧ z ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj z w) → False :=
      fun X hX hmiss => hno (h.exchange hq hyB hd hiA hz s1 hX hmiss)
    have zZ : z ∉ Z := fun hz' => ex m .refl (Or.inl ⟨rfl, hz'⟩)
    have zhits : ∀ j ∈ A, j ≠ i → ∃ w ∈ cls Y c j, F.Adj z w := by
      intro j hj hji
      by_contra hcon
      push Not at hcon
      exact ex j (avoid i hiD j hj hji) (Or.inr ⟨(mem_ac.1 hj).1, hcon⟩)
    refine ⟨?_, zZ, zhits⟩
    have s := nbr_split (F := F) (Y := Y) (Z := Z) (c := c) (m := m) z (J := A.erase i)
      (erase_subset _ _) (fun _ => 1) fun j hj =>
        one z j (zhits j (mem_of_mem_erase hj) (mem_erase.1 hj).1)
    rw [sum_const, smul_eq_mul, mul_one] at s
    have := zdeg z hz
    rw [if_neg zZ] at this
    have := card_erase_add_one hiA
    change deg F B z + (A.erase i).card ≤ deg F Y z at s
    omega
  have SN : ∀ z, (S z).card ≤ deg F B z := fun z => card_le_card fun y hy =>
    mem_filter.2 ⟨(solo z y hy).1, (solo z y hy).2.2.1⟩
  set hitsU : α → Prop := fun z => (U = m ∧ z ∉ Z) ∨ (U ≠ m ∧ ∃ w ∈ cls Y c U, F.Adj z w)
    with hhitsU
  set eT : α → ℕ := fun z => ∑ j ∈ T, ((cls Y c j).filter (F.Adj z)).card with heT
  -- the degree bound of a vertex of `V`
  have bound : ∀ z ∈ V, deg F B z + eT z + (if hitsU z then 1 else 0) ≤ 2 * q + 1 := by
    intro z hz
    set g : ℕ → ℕ := fun j => if j ∈ T then ((cls Y c j).filter (F.Adj z)).card else
      if j = U then (if hitsU z then 1 else 0) else 1 with hg
    have s := nbr_split (F := F) (Y := Y) (Z := Z) (c := c) (m := m) z (J := A.erase i)
      (erase_subset _ _) g fun j hj => by
        obtain ⟨hji, hjA⟩ := mem_erase.1 hj
        simp only [hg]
        split_ifs with hjT hjU hhit
        · exact le_rfl
        · have Um : U ≠ m := fun e => (mem_ac.1 hjA).1.ne (hjU.trans e)
          rcases hhit with ⟨e, _⟩ | ⟨_, hw⟩
          · exact absurd e Um
          · exact one z j (hjU ▸ hw)
        · exact Nat.zero_le _
        · have hjN : j ∉ N := fun hm => hjT (mem_erase.2 ⟨hji, hm⟩)
          refine one z j (hit i hiD z hz j hjA (fun hm => hjN ?_) hjU (fun e => hjN ?_)
            fun e => hjN ?_)
          · exact mem_insert_of_mem (mem_insert_of_mem hm)
          · exact e ▸ mem_insert_self _ _
          · exact e ▸ mem_insert_of_mem (mem_insert_self _ _)
    change deg F B z + ∑ j ∈ A.erase i, g j ≤ deg F Y z at s
    rw [← sum_sdiff TA] at s
    have gT : ∑ j ∈ T, g j = eT z := sum_congr rfl fun j hj => if_pos hj
    set R0 := A.erase i \ T with hR0
    have R0c : R0.card + q + 1 = A.card := by
      have a := card_sdiff_add_card_eq_card TA
      have b := card_erase_add_one hiA
      rw [← hR0] at a; omega
    have gR : ∀ j ∈ R0, j ≠ U → g j = 1 := fun j hj hjU => by
      simp only [hg]
      rw [if_neg (mem_sdiff.1 hj).2, if_neg hjU]
    have z' := zdeg z hz
    rw [gT] at s
    by_cases Um : U = m
    · have : ∑ j ∈ R0, g j = R0.card := by
        rw [card_eq_sum_ones]
        refine sum_congr rfl fun j hj => gR j hj fun e => ?_
        exact (mem_ac.1 (mem_of_mem_erase (mem_sdiff.1 hj).1)).1.ne (e.trans Um)
      have e : (if hitsU z then 1 else 0) = (if z ∈ Z then 0 else 1) := by
        by_cases hzZ : z ∈ Z
        · rw [if_pos hzZ, if_neg]
          rintro (⟨_, a⟩ | ⟨a, _⟩)
          exacts [a hzZ, a Um]
        · rw [if_neg hzZ, if_pos (show hitsU z from Or.inl ⟨Um, hzZ⟩)]
      rw [e]; omega
    · have UA : U ∈ A := hU.resolve_left Um
      have UR : U ∈ R0 := mem_sdiff.2 ⟨mem_erase.2 ⟨fun e => hUD (e ▸ hiD), UA⟩,
        fun hm => UN (mem_of_mem_erase hm)⟩
      have : ∑ j ∈ R0, g j + 1 = R0.card + (if hitsU z then 1 else 0) := by
        have a := sum_erase_add R0 g UR
        have b := card_erase_add_one UR
        have c1 : ∑ j ∈ R0.erase U, g j = (R0.erase U).card := by
          rw [card_eq_sum_ones]
          exact sum_congr rfl fun j hj => gR j (mem_of_mem_erase hj) (mem_erase.1 hj).1
        have c2 : g U = if hitsU z then 1 else 0 := by
          simp only [hg]
          rw [if_neg (fun hm => UN (mem_of_mem_erase hm)), if_true]
        omega
      have zZ := hitr Um i hiD z hz
      rw [if_neg zZ] at z'
      omega
  -- the counts
  set n : α → ℕ := fun y => (V.filter fun v => F.Adj v y).card with hn
  have npos : ∀ y ∈ B, 1 ≤ n y := fun y hy => by
    obtain ⟨w, hw, ha⟩ := h.hits hy hiA
    exact card_pos.2 ⟨w, mem_filter.2 ⟨hw, ha.symm⟩⟩
  set exc : α → ℕ := fun y => n y + (if n y = 1 then 1 else 0) - 2 with hexc
  set val : α → ℕ := fun z => deg F B z + (S z).card with hval
  set ext : α → Prop := fun z => deg F B z = 2 * q + 1 with hext
  set cost : α → ℕ := fun z => 2 * q - val z with hcost
  have swap : ∀ (P : α → α → Prop),
      ∑ z ∈ V, (B.filter (P z)).card = ∑ y ∈ B, (V.filter fun z => P z y).card := by
    intro P
    simp only [card_filter]
    exact sum_comm
  have vsum : ∑ z ∈ V, val z = ∑ y ∈ B, exc y + 2 * B.card := by
    have a : ∑ z ∈ V, deg F B z = ∑ y ∈ B, n y := by
      rw [show (∑ z ∈ V, deg F B z) = ∑ z ∈ V, (B.filter fun y => F.Adj z y).card from
        sum_congr rfl fun z _ => by unfold deg; congr]
      exact swap fun z y => F.Adj z y
    have b : ∑ z ∈ V, (S z).card = ∑ y ∈ B, (if n y = 1 then 1 else 0) := by
      have sw : (∑ z ∈ V, (S z).card) =
          ∑ y ∈ B, (V.filter fun z => V.filter (fun v => F.Adj v y) = {z}).card := by
        convert swap (fun z y => V.filter (fun v => F.Adj v y) = {z}) using 6
      rw [sw]
      refine sum_congr rfl fun y _ => ?_
      split_ifs with h1
      · obtain ⟨w, hw⟩ := card_eq_one.1 h1
        have wV : w ∈ V := (mem_filter.1 (hw ▸ mem_singleton_self w)).1
        rw [card_eq_one]
        refine ⟨w, ?_⟩
        ext z
        simp only [mem_filter, mem_singleton, hw, singleton_inj]
        exact ⟨fun h => h.2.symm, fun e => ⟨e ▸ wV, e.symm⟩⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        exact fun z _ e => h1 (card_eq_one.2 ⟨z, e⟩)
    rw [hval]
    simp only
    rw [sum_add_distrib, a, b, ← sum_add_distrib, card_eq_sum_ones B, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    have := npos y hy
    simp only [hexc]
    split_ifs <;> omega
  have vcost : ∀ z ∈ V, val z + cost z = 2 * q + (if ext z then 1 else 0) := by
    intro z hz
    have b := bound z hz
    simp only [hcost, hext, hval]
    rcases (S z).eq_empty_or_nonempty with e | ne
    · rw [e, card_empty, add_zero]
      split_ifs <;> omega
    · have := (solo_hits z hz ne).1
      have := SN z
      rw [if_neg (by omega)]
      omega
  set C := ∑ z ∈ V, cost z with hC
  set E := ∑ y ∈ B, exc y with hE
  set Vx := V.filter ext with hVx
  have nu : Vx.card = 2 + E + C := by
    have a : ∑ z ∈ V, val z + C = k * (2 * q) + Vx.card := by
      rw [hC, ← sum_add_distrib, sum_congr rfl vcost, sum_add_distrib, sum_const, smul_eq_mul,
        sum_boole, Nat.cast_id, Vk]
    rw [vsum, hB] at a
    have : 2 * (q * k + 1) = k * (2 * q) + 2 := by ring
    omega
  -- (i)
  obtain ⟨y, hy, z1, z2, z12, Ny, ext2, S1, N1⟩ : ∃ y ∈ B, ∃ z1 z2 : α, z1 ≠ z2 ∧
      V.filter (fun v => F.Adj v y) = {z1, z2} ∧ ext z2 ∧ S z1 = ∅ ∧ 2 * q ≤ deg F B z1 := by
    by_contra hcon
    set P : α → α → Prop := fun z w => exc w = 0 ∧ F.Adj z w ∧ ¬ ext z ∧ w ∉ S z ∧
      ∃ z' ∈ Vx, F.Adj z' w with hP
    have ys : ∀ w ∈ B, (Vx.filter fun z => F.Adj z w).card ≤
        3 * exc w + (V.filter fun z => P z w).card := by
      intro w hw
      have sub : (Vx.filter fun z => F.Adj z w) ⊆ V.filter fun v => F.Adj v w := fun z hz => by
        obtain ⟨a, b⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨(mem_filter.1 a).1, b⟩
      have le : (Vx.filter fun z => F.Adj z w).card ≤ n w := card_le_card sub
      rcases Nat.eq_zero_or_pos (exc w) with e0 | epos
      swap
      · have : n w ≤ exc w + 2 := by simp only [hexc]; split_ifs <;> omega
        omega
      rcases (Vx.filter fun z => F.Adj z w).eq_empty_or_nonempty with e | ⟨a, ha⟩
      · rw [e]; simp
      obtain ⟨haX, haw⟩ := mem_filter.1 ha
      obtain ⟨haV, hax⟩ := mem_filter.1 haX
      have aS : S a = ∅ := by
        rcases (S a).eq_empty_or_nonempty with e | ne
        · exact e
        have := (solo_hits a haV ne).1
        simp only [hext] at hax; omega
      have n2 : n w = 2 := by
        have h1 := npos w hw
        have : n w ≠ 1 := by
          intro e1
          obtain ⟨b, hb⟩ := card_eq_one.1 e1
          have : a ∈ V.filter fun v => F.Adj v w := mem_filter.2 ⟨haV, haw⟩
          rw [hb, mem_singleton] at this
          have : w ∈ S a := mem_filter.2 ⟨hw, this ▸ hb⟩
          rw [aS] at this
          exact notMem_empty _ this
        simp only [hexc, if_neg this] at e0
        omega
      -- the other neighbour is not extreme
      have other : ∀ b ∈ V, F.Adj b w → b ≠ a → ¬ ext b ∧ w ∉ S b := by
        intro b hbV hbw hba
        have two : V.filter (fun v => F.Adj v w) = {b, a} := by
          refine (eq_of_subset_of_card_le (insert_subset (mem_filter.2 ⟨hbV, hbw⟩)
            (singleton_subset_iff.2 (mem_filter.2 ⟨haV, haw⟩))) ?_).symm
          rw [card_pair hba]; exact n2.le
        refine ⟨fun bx => ?_, fun bS => ?_⟩
        · have bS : S b = ∅ := by
            rcases (S b).eq_empty_or_nonempty with e | ne
            · exact e
            have := (solo_hits b hbV ne).1
            simp only [hext] at bx; omega
          exact hcon ⟨w, hw, b, a, hba, two, hax, bS, by simp only [hext] at bx; omega⟩
        · have e := (mem_filter.1 bS).2
          have : a ∈ V.filter fun v => F.Adj v w := mem_filter.2 ⟨haV, haw⟩
          rw [e, mem_singleton] at this
          exact hba this.symm
      obtain ⟨b, hb, hba⟩ := exists_mem_ne (show 1 < n w by omega) a
      obtain ⟨hbV, hbw⟩ := mem_filter.1 hb
      have hPb : b ∈ V.filter fun z => P z w :=
        mem_filter.2 ⟨hbV, e0, hbw, (other b hbV hbw hba).1, (other b hbV hbw hba).2, a, haX, haw⟩
      have : (Vx.filter fun z => F.Adj z w).card ≤ 1 := by
        refine card_le_one.2 fun x hx x' hx' => ?_
        have key : ∀ x ∈ Vx.filter (fun z => F.Adj z w), x = a := by
          intro x hx
          by_contra hxa
          obtain ⟨hxX, hxw⟩ := mem_filter.1 hx
          exact (other x (mem_filter.1 hxX).1 hxw hxa).1 (mem_filter.1 hxX).2
        exact (key x hx).trans (key x' hx').symm
      have := card_pos.2 ⟨b, hPb⟩
      omega
    have zs : ∀ z ∈ V, (B.filter (P z)).card ≤ (2 * q - 1) * cost z := by
      intro z hz
      rcases (B.filter (P z)).eq_empty_or_nonempty with e | ⟨w, hw⟩
      · rw [e]; simp
      obtain ⟨hwB, e0, hzw, zx, wS, a, haX, haw⟩ := mem_filter.1 hw
      have cv := vcost z hz
      rw [if_neg zx, add_zero] at cv
      have le : (B.filter (P z)).card ≤ deg F B z - (S z).card := by
        have sub : B.filter (P z) ⊆ B.filter (F.Adj z) \ S z := fun u hu => by
          obtain ⟨huB, _, hzu, _, huS, _⟩ := mem_filter.1 hu
          exact mem_sdiff.2 ⟨mem_filter.2 ⟨huB, hzu⟩, huS⟩
        refine (card_le_card sub).trans ?_
        rw [card_sdiff_of_subset (show S z ⊆ B.filter (F.Adj z) from fun y hy =>
          mem_filter.2 ⟨(solo z y hy).1, (solo z y hy).2.2.1⟩)]
        exact le_rfl
      have big : cost z ≤ (2 * q - 1) * cost z := Nat.le_mul_of_pos_left _ (by omega)
      rcases (S z).eq_empty_or_nonempty with e | ne
      swap
      · have := (solo_hits z hz ne).1
        simp only [hval] at cv
        omega
      -- not solo: `z` cannot have `2q` neighbours outside
      have low : deg F B z < 2 * q := by
        by_contra hge
        obtain ⟨haV, hax⟩ := mem_filter.1 haX
        have haz : a ≠ z := fun e' => zx (e' ▸ hax)
        have n2 : n w = 2 := by
          have h1 := npos w hwB
          have : n w ≠ 1 := by
            intro e1
            obtain ⟨b, hb⟩ := card_eq_one.1 e1
            have x1 : a ∈ V.filter fun v => F.Adj v w := mem_filter.2 ⟨haV, haw⟩
            have x2' : z ∈ V.filter fun v => F.Adj v w := mem_filter.2 ⟨hz, hzw⟩
            rw [hb, mem_singleton] at x1 x2'
            exact haz (x1.trans x2'.symm)
          simp only [hexc, if_neg this] at e0
          omega
        have two : V.filter (fun v => F.Adj v w) = {z, a} := by
          refine (eq_of_subset_of_card_le (insert_subset (mem_filter.2 ⟨hz, hzw⟩)
            (singleton_subset_iff.2 (mem_filter.2 ⟨haV, haw⟩))) ?_).symm
          rw [card_pair haz.symm]; exact n2.le
        exact hcon ⟨w, hwB, z, a, haz.symm, two, hax, e, by omega⟩
      have le' : (B.filter (P z)).card ≤ deg F B z := le.trans (Nat.sub_le _ _)
      simp only [hval, e, card_empty, add_zero] at cv
      have c1 : 1 ≤ cost z := by omega
      have : (2 * q - 1) * 1 ≤ (2 * q - 1) * cost z := Nat.mul_le_mul_left _ c1
      have : (2 * q - 1) * cost z = (2 * q - 2) * cost z + cost z := by
        rw [show 2 * q - 1 = 2 * q - 2 + 1 by omega, add_mul, one_mul]
      have : (2 * q - 2) * 1 ≤ (2 * q - 2) * cost z := Nat.mul_le_mul_left _ c1
      omega
    have low : (2 * q + 1) * Vx.card ≤ (2 * q - 1) * (E + C) := by
      have a : ∑ z ∈ Vx, (B.filter (F.Adj z)).card = (2 * q + 1) * Vx.card := by
        rw [Nat.mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun z hz => (mem_filter.1 hz).2
      have b : ∑ z ∈ Vx, (B.filter (F.Adj z)).card =
          ∑ w ∈ B, (Vx.filter fun z => F.Adj z w).card := by
        simp only [card_filter]
        exact sum_comm
      have c1 := sum_le_sum ys
      have c2 : ∑ w ∈ B, (V.filter fun z => P z w).card = ∑ z ∈ V, (B.filter (P z)).card := by
        convert (swap P).symm using 6
      rw [sum_add_distrib, ← mul_sum, ← hE, c2] at c1
      have d1 := sum_le_sum zs
      rw [← mul_sum, ← hC] at d1
      have : 3 * E ≤ (2 * q - 1) * E := Nat.mul_le_mul_right _ (by omega)
      rw [mul_add]
      omega
    have : (2 * q + 1) * Vx.card = (2 * q - 1) * Vx.card + 2 * Vx.card := by
      rw [show 2 * q + 1 = 2 * q - 1 + 2 by omega, add_mul]
    have : (2 * q - 1) * (E + C) ≤ (2 * q - 1) * Vx.card := Nat.mul_le_mul_left _ (by omega)
    omega
  have mem12 : ∀ z, z = z1 ∨ z = z2 → z ∈ V ∧ F.Adj z y := by
    intro z hz
    have : z ∈ V.filter fun v => F.Adj v y := by
      rw [Ny]; exact mem_insert.2 (hz.imp id mem_singleton.2)
    exact mem_filter.1 this
  have z1V := (mem12 z1 (Or.inl rfl)).1
  have z2V := (mem12 z2 (Or.inr rfl)).1
  -- `z2` misses everything, `z1` misses all but at most one
  have bz2 := bound z2 z2V
  have bz1 := bound z1 z1V
  have N2 : deg F B z2 = 2 * q + 1 := ext2
  have e2 : eT z2 = 0 := by omega
  have U2 : ¬ hitsU z2 := fun hu => by rw [if_pos hu] at bz2; omega
  have missT : ∀ z j, j ∈ T → ((cls Y c j).filter (F.Adj z)).card = 0 →
      ∀ w ∈ cls Y c j, ¬ F.Adj z w := fun z j _ e w hw ha =>
    notMem_empty w (card_eq_zero.1 e ▸ mem_filter.2 ⟨hw, ha⟩)
  have missU : ∀ z, ¬ hitsU z → (U = m ∧ z ∈ Z) ∨ (U < m ∧ ∀ w ∈ cls Y c U, ¬ F.Adj z w) := by
    intro z hz
    rcases hU with e | UA
    · exact Or.inl ⟨e, by_contra fun h => hz (Or.inl ⟨e, h⟩)⟩
    · have Um := (mem_ac.1 UA).1
      exact Or.inr ⟨Um, fun w hw ha => hz (Or.inr ⟨Um.ne, w, hw, ha⟩)⟩
  obtain ⟨d, hd⟩ := good y hy
  -- (ii)
  have nbr : ∀ X ∈ T, ∀ v ∈ cls Y c X, ¬ F.Adj y v →
      ∃ z ∈ (V.erase z1).erase z2, F.Adj z v := by
    intro X hXT v hv hyv
    by_contra hcon
    push Not at hcon
    obtain ⟨hXi, hXN⟩ := mem_erase.1 hXT
    have hXA := NA hXN
    set J := (V.erase z1).erase z2 with hJ
    have memJ : ∀ w ∈ J, w ∈ V ∧ w ≠ z1 ∧ w ≠ z2 := fun w hw => by
      obtain ⟨a, b⟩ := mem_erase.1 hw
      obtain ⟨c1, c2⟩ := mem_erase.1 b
      exact ⟨c2, c1, a⟩
    have finish : ∀ a b : α, (a = z1 ∧ b = z2) ∨ (a = z2 ∧ b = z1) →
        (∀ w ∈ cls Y c X, ¬ F.Adj a w) → ¬ hitsU b → False := by
      intro a b hab aX bU
      have aV : a ∈ V := by rcases hab with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
      have bV : b ∈ V := by rcases hab with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
      have ab : a ≠ b := by
        rcases hab with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
        exacts [z12, z12.symm]
      have nJ : ∀ w ∈ J, w ≠ a ∧ w ≠ b := fun w hw => by
        rcases hab with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
        exacts [(memJ w hw).2, (memJ w hw).2.symm]
      have inJ : ∀ w ∈ V, w ≠ a → w ≠ b → w ∈ J := fun w hw h1 h2' => by
        refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hw⟩⟩ <;>
          rcases hab with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h1 <;> rw [e'] at h2' <;> assumption
      have yJ : y ∉ J := fun hm => disj i hiA y (memJ y hm).1 hy
      have vJ : v ∉ J := fun hm => hXi (clsj X i v hv (memJ v hm).1)
      have vy : v ≠ y := fun e => disj X hXA v hv (e ▸ hy)
      have aX' : a ∉ cls Y c X := fun hm => hXi (clsj X i a hm aV)
      set I : ℕ → Finset α := fun j => if j = i then insert v (insert y J) else
        if j = X then insert a ((cls Y c X).erase v) else cls Y c j with hI
      have Ii : I i = insert v (insert y J) := if_pos rfl
      have IX : I X = insert a ((cls Y c X).erase v) := by simp only [hI, if_neg hXi, if_true]
      have Io : ∀ j, j ≠ i → j ≠ X → I j = cls Y c j := fun j h1 h2' => by
        simp only [hI, if_neg h1, if_neg h2']
      have memI : ∀ j ∈ A, ∀ w ∈ I j,
          (j = i ∧ (w = v ∨ w = y ∨ w ∈ J)) ∨ (j = X ∧ (w = a ∨ (w ≠ v ∧ w ∈ cls Y c X))) ∨
          (j ≠ i ∧ j ≠ X ∧ w ∈ cls Y c j) := by
        intro j _ w hw
        by_cases hji : j = i
        · rw [hji, Ii] at hw
          simp only [mem_insert] at hw
          exact Or.inl ⟨hji, hw⟩
        by_cases hjX : j = X
        · rw [hjX, IX] at hw
          exact Or.inr (Or.inl ⟨hjX, (mem_insert.1 hw).imp id fun h => mem_erase.1 h⟩)
        · exact Or.inr (Or.inr ⟨hji, hjX, by rwa [Io j hji hjX] at hw⟩)
      -- where the vertices of the three kinds of new class come from
      have kindi : ∀ w, w = v ∨ w = y ∨ w ∈ J → ∀ j ∈ A, j ≠ i → j ≠ X → w ∉ cls Y c j := by
        rintro w (e | e | hw) j hj hji hjX hwj
        · exact hjX (clsj j X w hwj (e ▸ hv))
        · exact disj j hj w hwj (e ▸ hy)
        · exact hji (clsj j i w hwj (memJ w hw).1)
      have kindiX : ∀ w, w = v ∨ w = y ∨ w ∈ J → w = a ∨ (w ≠ v ∧ w ∈ cls Y c X) → False := by
        rintro w h1 (e | ⟨wv, wX⟩)
        · rcases h1 with e' | e' | hw
          · exact hXi (clsj X i a (by rw [← e, e']; exact hv) aV)
          · exact disj i hiA a aV (by rw [← e, e']; exact hy)
          · exact (nJ w hw).1 e
        · rcases h1 with e' | e' | hw
          · exact wv e'
          · exact disj X hXA w wX (e' ▸ hy)
          · exact hXi (clsj X i w wX (memJ w hw).1)
      have kindX : ∀ w, w = a ∨ (w ≠ v ∧ w ∈ cls Y c X) → ∀ j ∈ A, j ≠ i → j ≠ X →
          w ∉ cls Y c j := by
        rintro w (e | ⟨_, wX⟩) j _ hji hjX hwj
        · exact hji (clsj j i a (e ▸ hwj) aV)
        · exact hjX (clsj j X w hwj wX)
      refine h.moveN hno (X := U) (u := b) (R := B.erase y) (I := I) (d := d) hq N ?_ ?_ ?_ ?_
        ?_ ?_ (mem_cls.1 bV).1 path (missU b bU) hd
      · intro j _ hjN
        exact Io j (fun e => hjN (e ▸ iN)) (fun e => hjN (e ▸ hXN))
      · intro w
        constructor
        · rintro (hw | ⟨j, hj, hw⟩)
          · have hwB := mem_of_mem_erase hw
            exact mem_erase.2 ⟨fun e => disj i hiA b bV (e ▸ hwB), BY w hwB⟩
          rcases memI j hj w hw with ⟨_, e | e | hw⟩ | ⟨_, e | ⟨_, wX⟩⟩ | ⟨hji, _, wj⟩
          · exact mem_erase.2 ⟨fun e' => hXi (clsj X i b (by rw [← e', e]; exact hv) bV),
              e ▸ (mem_cls.1 hv).1⟩
          · exact mem_erase.2 ⟨fun e' => disj i hiA b bV (by rw [← e', e]; exact hy),
              e ▸ BY y hy⟩
          · exact mem_erase.2 ⟨(nJ w hw).2, (mem_cls.1 (memJ w hw).1).1⟩
          · exact mem_erase.2 ⟨e ▸ ab, e ▸ (mem_cls.1 aV).1⟩
          · exact mem_erase.2 ⟨fun e' => hXi (clsj X i b (e' ▸ wX) bV), (mem_cls.1 wX).1⟩
          · exact mem_erase.2 ⟨fun e' => hji (clsj j i b (e' ▸ wj) bV), (mem_cls.1 wj).1⟩
        · intro hw
          obtain ⟨wb, wY⟩ := mem_erase.1 hw
          by_cases wa : w = a
          · exact Or.inr ⟨X, hXA, by rw [IX, wa]; exact mem_insert_self _ _⟩
          by_cases wv : w = v
          · exact Or.inr ⟨i, hiA, by rw [Ii, wv]; exact mem_insert_self _ _⟩
          by_cases wy : w = y
          · exact Or.inr ⟨i, hiA, by
              rw [Ii, wy]; exact mem_insert_of_mem (mem_insert_self _ _)⟩
          by_cases wA : c w ∈ A
          · refine Or.inr ⟨c w, wA, ?_⟩
            have wc : w ∈ cls Y c (c w) := mem_cls.2 ⟨wY, rfl⟩
            by_cases wi : c w = i
            · rw [wi, Ii]
              exact mem_insert_of_mem (mem_insert_of_mem (inJ w (by rw [hV, ← wi]; exact wc) wa wb))
            by_cases wX : c w = X
            · rw [wX, IX]
              exact mem_insert_of_mem (mem_erase.2 ⟨wv, by rw [← wX]; exact wc⟩)
            · rwa [Io _ wi wX]
          · exact Or.inl (mem_erase.2 ⟨wy, mem_bk.2 ⟨wY, wA⟩⟩)
      · intro j hj w hw hwR
        obtain ⟨wy, hwB⟩ := mem_erase.1 hwR
        rcases memI j hj w hw with ⟨_, e | e | hw⟩ | ⟨_, e | ⟨_, wX⟩⟩ | ⟨_, _, wj⟩
        · exact disj X hXA v hv (e ▸ hwB)
        · exact wy e
        · exact disj i hiA w (memJ w hw).1 hwB
        · exact disj i hiA a aV (e ▸ hwB)
        · exact disj X hXA w wX hwB
        · exact disj j hj w wj hwB
      · intro p hp p' hp' w hw hw'
        rcases memI p hp w hw with ⟨e, k1⟩ | ⟨e, k1⟩ | ⟨n1, n2', k1⟩ <;>
          rcases memI p' hp' w hw' with ⟨e', k2⟩ | ⟨e', k2⟩ | ⟨n3, n4, k2⟩
        · exact e.trans e'.symm
        · exact (kindiX w k1 k2).elim
        · exact absurd k2 (kindi w k1 p' hp' n3 n4)
        · exact (kindiX w k2 k1).elim
        · exact e.trans e'.symm
        · exact absurd k2 (kindX w k1 p' hp' n3 n4)
        · exact absurd k1 (kindi w k2 p hp n1 n2')
        · exact absurd k1 (kindX w k2 p hp n1 n2')
        · exact clsj p p' w k1 k2
      · intro j _
        by_cases hji : j = i
        · rw [hji, Ii]
          have yn : ∀ w ∈ J, ¬ F.Adj y w := fun w hw ha => by
            have : w ∈ V.filter fun v => F.Adj v y := mem_filter.2 ⟨(memJ w hw).1, ha.symm⟩
            rw [Ny, mem_insert, mem_singleton] at this
            exact this.elim (memJ w hw).2.1 (memJ w hw).2.2
          have vn : ∀ w ∈ J, ¬ F.Adj v w := fun w hw ha => hcon w hw ha.symm
          intro p hp p' hp' hpp
          simp only [mem_insert] at hp hp'
          rcases hp with e | e | hp <;> rcases hp' with e' | e' | hp'
          · exact hpp.ne (e.trans e'.symm)
          · exact hyv (e ▸ e' ▸ hpp.symm)
          · exact vn p' hp' (e ▸ hpp)
          · exact hyv (e ▸ e' ▸ hpp)
          · exact hpp.ne (e.trans e'.symm)
          · exact yn p' hp' (e ▸ hpp)
          · exact vn p hp (e' ▸ hpp.symm)
          · exact yn p hp (e' ▸ hpp.symm)
          · exact h.indep i p (memJ p hp).1 p' (memJ p' hp').1 hpp
        by_cases hjX : j = X
        · rw [hjX, IX]
          intro p hp p' hp' hpp
          rcases mem_insert.1 hp with e | hp <;> rcases mem_insert.1 hp' with e' | hp'
          · exact hpp.ne (e.trans e'.symm)
          · exact aX p' (mem_of_mem_erase hp') (e ▸ hpp)
          · exact aX p (mem_of_mem_erase hp) (e' ▸ hpp.symm)
          · exact h.indep X p (mem_of_mem_erase hp) p' (mem_of_mem_erase hp') hpp
        · rw [Io j hji hjX]; exact h.indep j
      · intro j hj
        by_cases hji : j = i
        · have vy' : v ∉ insert y J := fun hm => (mem_insert.1 hm).elim vy vJ
          have c1 : J.card + 2 = V.card := by
            have a1 := card_erase_add_one (show z2 ∈ V.erase z1 from mem_erase.2 ⟨z12.symm, z2V⟩)
            have a2 := card_erase_add_one z1V
            rw [hJ]; omega
          rw [hji, Ii, card_insert_of_notMem vy', card_insert_of_notMem yJ]
          omega
        by_cases hjX : j = X
        · rw [hjX, IX, card_insert_of_notMem (fun hm => aX' (mem_of_mem_erase hm)),
            card_erase_add_one hv]
          exact h.card_ac hno hXA
        · rw [Io j hji hjX]; exact h.card_ac hno hj
    have e1 : ((cls Y c X).filter (F.Adj z2)).card = 0 := sum_eq_zero_iff.1 e2 X hXT
    by_cases hu1 : hitsU z1
    · rw [if_pos hu1] at bz1
      have e0 : eT z1 = 0 := by omega
      exact finish z1 z2 (Or.inl ⟨rfl, rfl⟩)
        (missT z1 X hXT (sum_eq_zero_iff.1 e0 X hXT)) U2
    · exact finish z2 z1 (Or.inr ⟨rfl, rfl⟩) (missT z2 X hXT e1) hu1
  -- (iii)
  set VT := T.biUnion fun j => cls Y c j with hVT
  have disT : (T : Set ℕ).PairwiseDisjoint fun j => cls Y c j := fun a _ b _ hab =>
    disjoint_left.2 fun w ha hb => hab (clsj a b w ha hb)
  have VTc : VT.card = q * k := by
    rw [card_biUnion disT, ← Tc, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => h.card_ac hno (mem_of_mem_erase (TA hj))
  have eTc : ∀ z, (VT.filter (F.Adj z)).card = eT z := by
    intro z
    rw [hVT, filter_biUnion, card_biUnion]
    intro a ha b hb hab
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disT ha hb hab)
  have yT : (VT.filter (F.Adj y)).card + 2 ≤ 2 * q := by
    have iT : i ∉ T := fun hm => (mem_erase.1 hm).1 rfl
    have s := nbr_split (F := F) (Y := Y) (Z := Z) (c := c) (m := m) y (J := A) subset_rfl
      (fun j => if j ∈ T then ((cls Y c j).filter (F.Adj y)).card else if j = i then 2 else 1)
      fun j hj => by
        split_ifs with hjT hji
        · exact le_rfl
        · have : (cls Y c i).filter (F.Adj y) = V.filter fun v => F.Adj v y :=
            filter_congr fun w _ => ⟨fun a => a.symm, fun a => a.symm⟩
          rw [hji, this, Ny, card_pair z12]
        · exact one y j (h.hits hy hj)
    have TA' : T ⊆ A := TA.trans (erase_subset _ _)
    change deg F B y + _ ≤ deg F Y y at s
    rw [← sum_sdiff TA'] at s
    have gT : ∑ j ∈ T, (if j ∈ T then ((cls Y c j).filter (F.Adj y)).card else
        if j = i then 2 else 1) = eT y := sum_congr rfl fun j hj => if_pos hj
    have iR : i ∈ A \ T := mem_sdiff.2 ⟨hiA, iT⟩
    have gR : ∑ j ∈ A \ T, (if j ∈ T then ((cls Y c j).filter (F.Adj y)).card else
        if j = i then 2 else 1) = (A \ T).card + 1 := by
      rw [← sum_erase_add _ _ iR, if_neg iT, if_pos rfl]
      have c1 : ∑ j ∈ (A \ T).erase i, (if j ∈ T then ((cls Y c j).filter (F.Adj y)).card else
          if j = i then 2 else 1) = ((A \ T).erase i).card := by
        rw [card_eq_sum_ones]
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨hji, hj'⟩ := mem_erase.1 hj
        rw [if_neg (mem_sdiff.1 hj').2, if_neg hji]
      have := card_erase_add_one iR
      omega
    rw [gT, gR] at s
    have := card_sdiff_add_card_eq_card TA'
    have := Bdeg y hy
    rw [eTc]; omega
  set W := (V.erase z1).erase z2 with hW
  have low : q * k + 2 ≤ 2 * q + ∑ z ∈ W, eT z := by
    have sub : VT ⊆ VT.filter (F.Adj y) ∪ W.biUnion fun z => VT.filter (F.Adj z) := by
      intro v hv
      by_cases hyv : F.Adj y v
      · exact mem_union_left _ (mem_filter.2 ⟨hv, hyv⟩)
      obtain ⟨X, hXT, hvX⟩ := mem_biUnion.1 hv
      obtain ⟨z, hz, ha⟩ := nbr X hXT v hvX hyv
      exact mem_union_right _ (mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨hv, ha⟩⟩)
    have a := (card_le_card sub).trans (card_union_le _ _)
    have b : (W.biUnion fun z => VT.filter (F.Adj z)).card ≤ ∑ z ∈ W, eT z :=
      card_biUnion_le.trans_eq (sum_congr rfl fun z _ => eTc z)
    omega
  set Ws := W.filter fun z => (S z).Nonempty with hWs
  set Wn := W.filter fun z => ¬ (S z).Nonempty ∧ ¬ ext z with hWn
  set Wx := W.filter ext with hWx
  have WV : W ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
  have up : ∑ z ∈ W, eT z ≤ C + q * Ws.card + Wn.card := by
    have pt : ∀ z ∈ V, eT z ≤ cost z + (if (S z).Nonempty then q else 0) +
        (if ¬ (S z).Nonempty ∧ ¬ ext z then 1 else 0) := by
      intro z hz
      have b := bound z hz
      have cv := vcost z hz
      by_cases ne : (S z).Nonempty
      · obtain ⟨Nq, zZ, zhits⟩ := solo_hits z hz ne
        have hu : hitsU z := by
          rcases hU with e | UA
          · exact Or.inl ⟨e, zZ⟩
          · exact Or.inr ⟨(mem_ac.1 UA).1.ne,
              zhits U UA fun e => hUD (e ▸ hiD)⟩
        rw [if_pos hu] at b
        rw [if_pos ne, if_neg (fun h => h.1 ne)]
        rw [if_neg (show ¬ ext z from fun h => by simp only [hext] at h; omega)] at cv
        have := SN z
        simp only [hval] at cv
        omega
      · have e := not_nonempty_iff_eq_empty.1 ne
        simp only [hval, e, card_empty, add_zero] at cv
        rw [if_neg ne]
        by_cases zx : ext z
        · rw [if_neg (fun h => h.2 zx)]
          have : deg F B z = 2 * q + 1 := zx
          omega
        · rw [if_pos ⟨ne, zx⟩]
          rw [if_neg zx] at cv
          omega
    refine (sum_le_sum fun z hz => pt z (WV hz)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← hWs,
      sum_boole, Nat.cast_id, ← hWn, Nat.mul_comm Ws.card]
    have : ∑ z ∈ W, cost z ≤ C := sum_le_sum_of_subset WV
    omega
  have Wc : W.card + 2 = k := by
    have a1 := card_erase_add_one (show z2 ∈ V.erase z1 from mem_erase.2 ⟨z12.symm, z2V⟩)
    have a2 := card_erase_add_one z1V
    rw [hW]; omega
  have parts : Ws.card + Wn.card + Wx.card ≤ W.card := by
    have d1 : Disjoint Ws Wn := disjoint_filter.2 fun z _ h h' => h'.1 h
    have d2 : Disjoint (Ws ∪ Wn) Wx := by
      refine disjoint_left.2 fun z hz hx => ?_
      obtain ⟨zW, zx⟩ := mem_filter.1 hx
      rcases mem_union.1 hz with hz | hz
      · have := (solo_hits z (WV zW) (mem_filter.1 hz).2).1
        simp only [hext] at zx; omega
      · exact (mem_filter.1 hz).2.2 zx
    have sub : Ws ∪ Wn ∪ Wx ⊆ W :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have := card_le_card sub
    rwa [card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  have xs : Vx.card ≤ Wx.card + 2 := by
    have sub : Vx ⊆ insert z1 (insert z2 Wx) := fun z hz => by
      obtain ⟨zV, zx⟩ := mem_filter.1 hz
      simp only [mem_insert]
      by_cases e1 : z = z1
      · exact Or.inl e1
      by_cases e2' : z = z2
      · exact Or.inr (Or.inl e2')
      exact Or.inr (Or.inr (mem_filter.2 ⟨mem_erase.2 ⟨e2', mem_erase.2 ⟨e1, zV⟩⟩, zx⟩))
    have := (card_le_card sub).trans (card_insert_le _ _)
    have := card_insert_le z2 Wx
    omega
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, k = Ws.card + 2 + t := ⟨k - 2 - Ws.card, by omega⟩
  have e1 : (p + 1) * k = p * Ws.card + 2 * p + p * t + Ws.card + 2 + t := by
    conv_lhs => rw [ht]
    ring
  have e2' : (p + 1) * Ws.card = p * Ws.card + Ws.card := by ring
  omega

end CliqueFactors.Three

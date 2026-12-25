import CliqueFactors.Three.Throw
import CliqueFactors.Three.Count

/-!
# Three deficient vertices: the clean case, outside the gap

Section 2.1 of `notes/T3-ALL-M-PROOF.md`, in the notation of `Three/State.lean`, except for the
case `q = t + 1`, `|M| = 3`, which is not proved here.
-/

namespace CliqueFactors.Three

open Finset Relation CliqueFactors
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {Y Z : Finset α} {c : α → ℕ} {m k x0 : ℕ}

/-- an accessible class has an outlet vertex -/
theorem outlet {i : ℕ} (hi : i ∈ Ac F Y Z c m) :
    ∃ u ∈ cls Y c i, ∃ X, ReflTransGen (Rav F Y Z c m i) X m ∧
      ((X = m ∧ u ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj u w)) := by
  obtain ⟨him, hr⟩ := mem_ac.1 hi
  -- follow the path until its last visit to `i`
  have key : ∀ a, ReflTransGen (Rf F Y Z c m) a m → a ≠ m →
      (a ≠ i ∧ ReflTransGen (Rav F Y Z c m i) a m) ∨
      ∃ X, ReflTransGen (Rav F Y Z c m i) X m ∧ Rf F Y Z c m i X := by
    intro a h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact fun h => absurd rfl h
    | @head a b hab _ ih =>
      intro _
      by_cases hbm : b = m
      · by_cases hai : a = i
        · exact Or.inr ⟨m, .refl, hai ▸ hbm ▸ hab⟩
        · exact Or.inl ⟨hai, .single ⟨hbm ▸ hab, hai, him.ne'⟩⟩
      rcases ih hbm with ⟨hbi, p⟩ | h'
      · by_cases hai : a = i
        · exact Or.inr ⟨b, p, hai ▸ hab⟩
        · exact Or.inl ⟨hai, p.head ⟨hab, hai, hbi⟩⟩
      · exact Or.inr h'
  rcases key i hr him.ne with ⟨h, _⟩ | ⟨X, p, hX⟩
  · exact absurd rfl h
  obtain ⟨_, hX⟩ := hX
  rcases hX with ⟨rfl, u, hu, huZ⟩ | ⟨hXm, harc⟩
  · exact ⟨u, hu, _, p, Or.inl ⟨rfl, huZ⟩⟩
  · obtain ⟨_, u, hu, hmiss⟩ := arc_iff.1 harc
    exact ⟨u, hu, X, p, Or.inr ⟨hXm, hmiss⟩⟩

/-- **2.1, outside the gap.** `D` is a set of accessible classes without the two high vertices,
`M` a set of further classes; `m` is the root, which a vertex hits when it is not in `Z`. -/
theorem Rt.clean (h : Rt F Y m k x0 c) (hno : ¬ Finish F Y Z m k) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : q + (Ac F Y Z c m).card = m)
    (hB : (Bk Y c (Ac F Y Z c m)).card = q * k + 1) {x2 x3 : α}
    (hdeg : ∀ v ∈ Y, v ≠ x2 → v ≠ x3 → deg F Y v + (if v ∈ Z then 0 else 1) ≤ m)
    (h2 : x2 ∉ Bk Y c (Ac F Y Z c m)) (h3 : x3 ∉ Bk Y c (Ac F Y Z c m))
    (hmax : ∀ c' x0', Rt F Y m k x0' c' → x2 ∉ Bk Y c' (Ac F Y Z c' m) →
      x3 ∉ Bk Y c' (Ac F Y Z c' m) →
      (∃ j ∈ Ac F Y Z c' m, x2 ∉ cls Y c' j ∧ x3 ∉ cls Y c' j) →
      (Ac F Y Z c' m).card ≤ (Ac F Y Z c m).card)
    {D M : Finset ℕ} (hD : D ⊆ Ac F Y Z c m) (hDne : D.Nonempty)
    (normal : ∀ i ∈ D, x2 ∉ cls Y c i ∧ x3 ∉ cls Y c i)
    (avoid : ∀ i ∈ D, ∀ j ∈ Ac F Y Z c m, j ≠ i → ReflTransGen (Rav F Y Z c m i) j m)
    (hit : ∀ i ∈ D, ∀ z ∈ cls Y c i, ∀ j ∈ Ac F Y Z c m, j ∉ D → j ∉ M →
      ∃ w ∈ cls Y c j, F.Adj z w)
    (hitr : m ∉ M → ∀ i ∈ D, ∀ z ∈ cls Y c i, z ∉ Z)
    (nogap : q ≤ D.card ∨ D.card + M.card ≤ q + 1) : False := by
  set A := Ac F Y Z c m with hA
  set B := Bk Y c A with hBdef
  have disj : ∀ j ∈ A, ∀ v ∈ cls Y c j, v ∉ B := fun j hj v hv hvB =>
    (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)
  have cY : ∀ j, ∀ v ∈ cls Y c j, v ∈ Y := fun j v hv => (mem_cls.1 hv).1
  have BY : ∀ v ∈ B, v ∈ Y := fun v hv => (mem_bk.1 hv).1
  have Bdeg : ∀ y ∈ B, deg F Y y + 1 ≤ m := fun y hy => by
    have := hdeg y (BY y hy) (fun e => h2 (e ▸ hy)) (fun e => h3 (e ▸ hy))
    rwa [if_neg (h.bk_notZ hy)] at this
  -- neighbours of `v` in `B` and one in each of the classes of `J`
  have split : ∀ v, ∀ J ⊆ A, ∀ g : ℕ → ℕ,
      (∀ j ∈ J, g j ≤ ((cls Y c j).filter (F.Adj v)).card) →
      deg F B v + ∑ j ∈ J, g j ≤ deg F Y v := by
    intro v J hJ g hg
    have dis : (J : Set ℕ).PairwiseDisjoint fun j => (cls Y c j).filter (F.Adj v) := by
      intro a _ b _ hab
      refine disjoint_left.2 fun w hwa hwb => hab ?_
      exact (mem_cls.1 (mem_filter.1 hwa).1).2.symm.trans (mem_cls.1 (mem_filter.1 hwb).1).2
    have dB : Disjoint (B.filter (F.Adj v)) (J.biUnion fun j => (cls Y c j).filter (F.Adj v)) := by
      refine disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨j, hj, hwj⟩ := mem_biUnion.1 hw'
      exact disj j (hJ hj) w (mem_filter.1 hwj).1 (mem_filter.1 hw).1
    have sub : B.filter (F.Adj v) ∪ J.biUnion (fun j => (cls Y c j).filter (F.Adj v)) ⊆
        Y.filter (F.Adj v) := by
      intro w hw
      rcases mem_union.1 hw with hw | hw
      · exact mem_filter.2 ⟨BY w (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
      · obtain ⟨j, _, hwj⟩ := mem_biUnion.1 hw
        exact mem_filter.2 ⟨cY j w (mem_filter.1 hwj).1, (mem_filter.1 hwj).2⟩
    have := card_le_card sub
    rw [card_union_of_disjoint dB, card_biUnion dis] at this
    have := Nat.add_le_add_left (sum_le_sum hg) (B.filter (F.Adj v)).card
    unfold deg
    omega
  have one : ∀ v j, (∃ w ∈ cls Y c j, F.Adj v w) → 1 ≤ ((cls Y c j).filter (F.Adj v)).card :=
    fun v j ⟨w, hw, ha⟩ => card_pos.2 ⟨w, mem_filter.2 ⟨hw, ha⟩⟩
  -- the solo sets
  set S : α → ℕ → Finset α := fun z i => B.filter fun y =>
    (cls Y c i).filter (fun v => F.Adj v y) = {z} with hS
  have solo : ∀ z i y, y ∈ S z i → y ∈ B ∧ z ∈ cls Y c i ∧ F.Adj z y ∧
      ∀ w ∈ cls Y c i, F.Adj y w → w = z := by
    intro z i y hy
    obtain ⟨hyB, e⟩ := mem_filter.1 hy
    have hz : z ∈ (cls Y c i).filter (fun v => F.Adj v y) := e ▸ mem_singleton_self z
    refine ⟨hyB, (mem_filter.1 hz).1, (mem_filter.1 hz).2, fun w hw ha => ?_⟩
    have : w ∈ (cls Y c i).filter (fun v => F.Adj v y) := mem_filter.2 ⟨hw, ha.symm⟩
    rw [e] at this
    exact mem_singleton.1 this
  have good : ∀ y ∈ B, ∃ d, Equit F (B.erase y) q k d := by
    intro y hy
    refine hs_all α q F (B.erase y) k ?_ fun v hv => ?_
    · rw [card_erase_of_mem hy, hB, Nat.mul_comm]; omega
    have hv' := mem_of_mem_erase hv
    have s := split v A subset_rfl (fun _ => 1) fun j hj => one v j (h.hits hv' hj)
    rw [sum_const, smul_eq_mul, mul_one] at s
    have := Bdeg v hv'
    have : deg F (B.erase y) v ≤ deg F B v :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  have zdeg : ∀ i ∈ D, ∀ z ∈ cls Y c i, deg F Y z + (if z ∈ Z then 0 else 1) ≤ m :=
    fun i hi z hz => hdeg z (cY i z hz) (fun e => (normal i hi).1 (e ▸ hz))
      (fun e => (normal i hi).2 (e ▸ hz))
  -- a solo vertex hits every other accessible class and the root, and its solo set is a clique
  have solo_facts : ∀ i ∈ D, ∀ z y, y ∈ S z i →
      deg F B z ≤ q ∧ ∀ y' ∈ S z i, y' ≠ y → F.Adj y y' := by
    intro i hi z y hy
    obtain ⟨hyB, hz, hzy, s1⟩ := solo z i y hy
    have hiA := hD hi
    obtain ⟨d, hd⟩ := good y hyB
    have ex : ∀ X, ReflTransGen (Rav F Y Z c m i) X m →
        (X = m ∧ z ∈ Z) ∨ (X < m ∧ ∀ w ∈ cls Y c X, ¬ F.Adj z w) → False :=
      fun X hX hmiss => hno (h.exchange hq hyB hd hiA hz s1 hX hmiss)
    have zZ : z ∉ Z := fun hz' => ex m .refl (Or.inl ⟨rfl, hz'⟩)
    have zhits : ∀ j ∈ A.erase i, ∃ w ∈ cls Y c j, F.Adj z w := by
      intro j hj
      obtain ⟨hji, hjA⟩ := mem_erase.1 hj
      by_contra hcon
      push Not at hcon
      exact ex j (avoid i hi j hjA hji) (Or.inr ⟨(mem_ac.1 hjA).1, hcon⟩)
    have zq : deg F B z ≤ q := by
      have s := split z (A.erase i) (erase_subset _ _) (fun _ => 1) fun j hj =>
        one z j (zhits j hj)
      rw [sum_const, smul_eq_mul, mul_one] at s
      have := zdeg i hi z hz
      rw [if_neg zZ] at this
      have := card_erase_add_one hiA
      omega
    refine ⟨zq, fun y' hy' hne => ?_⟩
    by_contra hyy
    obtain ⟨hy'B, _, _, s2⟩ := solo z i y' hy'
    obtain ⟨u, hu, X, hX, hmiss⟩ := outlet hiA
    have huz : u ≠ z := fun e => ex X hX (e ▸ hmiss)
    have keep : ∀ j ∈ A, ReflTransGen (Rkeep F Y Z c m i y) j m ∨
        ReflTransGen (Rkeep F Y Z c m i y) j i := by
      intro j hj
      by_cases hji : j = i
      · exact Or.inr (hji ▸ .refl)
      · exact Or.inl (rtg_mono (fun a b hab => ⟨hab.1, hab.2.1, fun e => absurd e hab.2.2⟩)
          (avoid i hi j hj hji))
    obtain ⟨c', x0', new, hss, hkeep, hnew⟩ := h.gain hno hq hiA hyB hy'B (Ne.symm hne) hyy hz
      s1 s2 hzy.symm zq hd hu huz hX hmiss keep
    have hcard : A.card < (Ac F Y Z c' m).card := card_lt_card hss
    -- a high vertex stays accessible
    have high : ∀ x, x ∉ B → (∀ i ∈ D, x ∉ cls Y c i) →
        x ∉ Bk Y c' (Ac F Y Z c' m) ∧ ∀ j ∈ A, x ∉ cls Y c j → x ∉ cls Y c' j := by
      intro x xB xD
      have stay : ∀ j ∈ A, x ∉ cls Y c j → x ∉ cls Y c' j := by
        intro j hj hx hx'
        by_cases hji : j = i
        · rw [hji, hnew] at hx'
          rcases mem_insert.1 hx' with e | hx'
          · exact xB (e ▸ hyB)
          · exact hx (hji ▸ mem_of_mem_erase hx')
        · rw [hkeep j hj hji] at hx'; exact hx hx'
      refine ⟨fun hx => ?_, stay⟩
      obtain ⟨xY, xA⟩ := mem_bk.1 hx
      have hcx : c x ∈ A := by
        by_contra hc
        exact xB (mem_bk.2 ⟨xY, hc⟩)
      have hxi : c x ≠ i := fun e => xD i hi (mem_cls.2 ⟨xY, e⟩)
      have : x ∈ cls Y c' (c x) := by
        rw [hkeep _ hcx hxi]; exact mem_cls.2 ⟨xY, rfl⟩
      exact xA ((mem_cls.1 this).2.symm ▸ hss.subset hcx)
    have H2 := high x2 h2 fun i hi => (normal i hi).1
    have H3 := high x3 h3 fun i hi => (normal i hi).2
    have norm' : ∃ j ∈ Ac F Y Z c' m, x2 ∉ cls Y c' j ∧ x3 ∉ cls Y c' j := by
      refine ⟨i, hss.subset hiA, ?_, ?_⟩ <;> rw [hnew] <;> intro hm <;>
        rcases mem_insert.1 hm with e | hm
      · exact h2 (e ▸ hyB)
      · exact (normal i hi).1 (mem_of_mem_erase hm)
      · exact h3 (e ▸ hyB)
      · exact (normal i hi).2 (mem_of_mem_erase hm)
    have : (Ac F Y Z c' m).card ≤ A.card := hmax c' x0' new H2.1 H3.1 norm'
    omega
  -- the value of a vertex
  have Ssub : ∀ z i, S z i ⊆ B.filter (F.Adj z) := fun z i y hy =>
    mem_filter.2 ⟨(solo z i y hy).1, (solo z i y hy).2.2.1⟩
  by_cases hqt : q ≤ D.card
  · -- the clique count
    set V := D.biUnion fun i => cls Y c i with hV
    set R : α → α → Prop := fun z y => ∃ i ∈ D, y ∈ S z i with hR
    have Ri : ∀ z y i, R z y → z ∈ cls Y c i → i ∈ D ∧ y ∈ S z i := by
      rintro z y i ⟨j, hj, hy⟩ hz
      have := (mem_cls.1 (solo z j y hy).2.1).2.symm.trans (mem_cls.1 hz).2
      exact this ▸ ⟨hj, hy⟩
    have cc := clique_count R B V (fun y => deg F B y) q D.card hqt
      (fun y hy => by
        have s := split y A subset_rfl (fun _ => 1) fun j hj => one y j (h.hits hy hj)
        rw [sum_const, smul_eq_mul, mul_one] at s
        have := Bdeg y hy
        omega)
      (fun z hz y hy hzy => by
        obtain ⟨i, hi, hzi⟩ := mem_biUnion.1 hz
        obtain ⟨_, hyS⟩ := Ri z y i hzy hzi
        have sub : B.filter (fun w => R z w) ⊆ insert y (B.filter (F.Adj y)) := by
          intro w hw
          obtain ⟨_, hzw⟩ := mem_filter.1 hw
          have hwS := (Ri z w i hzw hzi).2
          by_cases hwy : w = y
          · exact mem_insert.2 (Or.inl hwy)
          · exact mem_insert_of_mem (mem_filter.2
              ⟨(solo z i w hwS).1, (solo_facts i hi z y hyS).2 w hwS hwy⟩)
        exact (card_le_card sub).trans (card_insert_le _ _))
      (fun y hy => by
        set P := D.filter fun i => ∃ z, y ∈ S z i with hP
        set N := D.filter fun i => ¬ ∃ z, y ∈ S z i with hN
        have PN : P.card + N.card = D.card := card_filter_add_card_filter_not _
        have two : ∀ i ∈ N, 2 ≤ ((cls Y c i).filter (F.Adj y)).card := by
          intro i hi
          obtain ⟨hiD, hns⟩ := mem_filter.1 hi
          have h1 := one y i (h.hits hy (hD hiD))
          by_contra hlt
          obtain ⟨z, hz⟩ := card_eq_one.1
            (show ((cls Y c i).filter (F.Adj y)).card = 1 by omega)
          refine hns ⟨z, mem_filter.2 ⟨hy, ?_⟩⟩
          rw [← hz]
          exact filter_congr fun v _ => ⟨fun a => a.symm, fun a => a.symm⟩
        have s := split y A subset_rfl (fun j => 1 + if j ∈ N then 1 else 0) fun j hj => by
          split_ifs with hjN
          · exact two j hjN
          · simpa using one y j (h.hits hy hj)
        have NA : N ⊆ A := (filter_subset _ _).trans hD
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, filter_mem_eq_inter,
          inter_eq_right.2 NA] at s
        simp only [Nat.cast_id] at s
        have PV : P.card ≤ (V.filter fun z => R z y).card := by
          have ex : ∀ i ∈ P, ∃ z, y ∈ S z i := fun i hi => (mem_filter.1 hi).2
          rcases P.eq_empty_or_nonempty with e | ⟨i0, hi0⟩
          · rw [e]; simp
          haveI : Nonempty α := ⟨y⟩
          choose! f hf using ex
          refine card_le_card_of_injOn f (fun i hi => ?_) fun a ha b hb e => ?_
          · have hiD := (mem_filter.1 hi).1
            refine mem_filter.2 ⟨mem_biUnion.2 ⟨i, hiD, (solo _ i y (hf i hi)).2.1⟩,
              i, hiD, hf i hi⟩
          · have h1 := (mem_cls.1 (solo _ a y (hf a ha)).2.1).2
            have h2 := (mem_cls.1 (solo _ b y (hf b hb)).2.1).2
            rw [← h1, ← h2, e]
        have := Bdeg y hy
        omega)
    have sub : (V.filter fun z => ∃ y ∈ B, R z y) ⊆ V := filter_subset _ _
    have Vc : V.card ≤ D.card * k := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun i hi => (h.card_ac hno (hD hi)).le
    have := cc.trans (Nat.mul_le_mul_left q ((card_le_card sub).trans Vc))
    rw [hB] at this
    have h1 : 1 ≤ D.card := hDne.card_pos
    nlinarith
  · -- the half count
    obtain ⟨i, hi⟩ := hDne
    have hiA := hD hi
    have hm := nogap.resolve_left hqt
    have value : ∀ z ∈ cls Y c i, deg F B z + (S z i).card ≤ 2 * q := by
      intro z hz
      rcases (S z i).eq_empty_or_nonempty with e | ⟨y, hy⟩
      · rw [e, card_empty, add_zero]
        set J := A \ (D ∪ M) with hJ
        have s := split z J sdiff_subset (fun _ => 1) fun j hj => by
          obtain ⟨hjA, hj'⟩ := mem_sdiff.1 hj
          rw [mem_union, not_or] at hj'
          exact one z j (hit i hi z hz j hjA hj'.1 hj'.2)
        rw [sum_const, smul_eq_mul, mul_one] at s
        have hz' := zdeg i hi z hz
        have key : A.card + 1 ≤ J.card + D.card + M.card + (if z ∈ Z then 0 else 1) := by
          have JA : A.card ≤ J.card + (D ∪ M.erase m).card := by
            refine (card_le_card fun j hj => ?_).trans (card_union_le _ _)
            by_cases hj' : j ∈ D ∪ M
            · refine mem_union_right _ ?_
              rcases mem_union.1 hj' with h' | h'
              · exact mem_union_left _ h'
              · exact mem_union_right _ (mem_erase.2 ⟨(mem_ac.1 hj).1.ne, h'⟩)
            · exact mem_union_left _ (mem_sdiff.2 ⟨hj, hj'⟩)
          have DM := card_union_le D (M.erase m)
          by_cases hmM : m ∈ M
          · have := card_erase_add_one hmM
            split_ifs <;> omega
          · rw [if_neg (hitr hmM i hi z hz)]
            have := card_erase_le (s := M) (a := m)
            omega
        omega
      · have := (solo_facts i hi z y hy).1
        have : (S z i).card ≤ deg F B z := card_le_card (Ssub z i)
        omega
    have hc := half_count (fun z y => F.Adj z y) B (cls Y c i) fun y hy => by
      obtain ⟨w, hw, ha⟩ := h.hits hy hiA
      exact ⟨w, hw, ha.symm⟩
    have := hc.trans (sum_le_sum fun z hz => value z hz)
    rw [sum_const, smul_eq_mul, h.card_ac hno hiA, hB] at this
    nlinarith

end CliqueFactors.Three

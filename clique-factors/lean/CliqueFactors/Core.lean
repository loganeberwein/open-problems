import CliqueFactors.Tools

/-!
# The rooted augmentation theorem (Theorem A) and Hajnal–Szemerédi

Theorem A is proved for classes of size `k`, assuming Hajnal–Szemerédi for fewer than `m`
colours (steps A1–A7).  Hajnal–Szemerédi for `m` colours then follows from Theorem A by induction
on the number of edges, so both are obtained by one strong induction on `m`.
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W S : Finset α} {c : α → ℕ} {m k : ℕ}

/-- a rooted colouring: class `r` is the set `S` of size `k − 1`, class `p` has size `k + 1`,
all other classes have size `k` -/
def Rooted (F : SimpleGraph α) (W : Finset α) (m k r : ℕ) (S : Finset α) (c : α → ℕ) : Prop :=
  (∀ v ∈ W, c v < m) ∧ Proper F W c ∧ cls W c r = S ∧
    ∃ p, p < m ∧ p ≠ r ∧ (cls W c p).card = k + 1 ∧
      ∀ i < m, i ≠ r → i ≠ p → (cls W c i).card = k

/-- the classes from which the root class is reachable -/
noncomputable def Acc (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (m r : ℕ) : Finset ℕ :=
  (range m).filter fun i => Relation.ReflTransGen (Arc F W c) i r

/-- **Theorem A** (classes of size `k`), given Hajnal–Szemerédi for fewer colours. -/
theorem core (m : ℕ) (hs : ∀ q < m, HS α q) (F : SimpleGraph α) (W : Finset α) (k : ℕ)
    (S : Finset α) (x : α) (hW : W.card = k * m) (hSW : S ⊆ W) (hSk : S.card + 1 = k)
    (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) (hxW : x ∈ W) (hxS : x ∉ S)
    (hrest : ∃ d, Equit F (W \ insert x S) (m - 1) k d)
    (hdeg : ∀ v ∈ W, v ∉ S → deg F W v + 1 ≤ m)
    (hsum : ∑ s ∈ S, deg F W s ≤ k * (m - 1)) : ∃ c, Equit F W m k c := by
  by_contra hno
  obtain ⟨d, hd1, hd2, hd3⟩ := hrest
  have hxdeg := hdeg x hxW hxS
  have hm1 : 1 ≤ m := by omega
  have hrm : m - 1 < m := by omega
  -- `x` has a neighbour in `S`
  have hxnb : ∃ s ∈ S, F.Adj x s := by
    by_contra h
    push Not at h
    set c0 : α → ℕ := fun v => if v ∈ insert x S then m - 1 else d v with hc0
    have hin : ∀ v ∈ insert x S, c0 v = m - 1 := fun v hv => if_pos hv
    have hout : ∀ v, v ∉ insert x S → c0 v = d v := fun v hv => if_neg hv
    have hlt : ∀ v ∈ W, v ∉ insert x S → c0 v < m - 1 := fun v hv hn => by
      rw [hout v hn]; exact hd1 v (mem_sdiff.2 ⟨hv, hn⟩)
    have hnadj : ∀ a ∈ insert x S, ∀ b ∈ insert x S, ¬ F.Adj a b := by
      intro a ha b hb hab
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact hab.ne (ha'.trans hb'.symm)
      · exact h b hb' (ha' ▸ hab)
      · exact h a ha' (hb' ▸ hab.symm)
      · exact hSind a ha' b hb' hab
    refine hno ⟨c0, fun v hv => ?_, fun a ha b hb hab heq => ?_, fun i hi => ?_⟩
    · by_cases hv' : v ∈ insert x S
      · rw [hin v hv']; omega
      · exact (hlt v hv hv').trans_le (by omega)
    · by_cases ha' : a ∈ insert x S <;> by_cases hb' : b ∈ insert x S
      · exact hnadj a ha' b hb' hab
      · rw [hin a ha'] at heq; exact absurd (hlt b hb hb') (by omega)
      · rw [hin b hb'] at heq; exact absurd (hlt a ha ha') (by omega)
      · rw [hout a ha', hout b hb'] at heq
        exact hd2 a (mem_sdiff.2 ⟨ha, ha'⟩) b (mem_sdiff.2 ⟨hb, hb'⟩) hab heq
    · by_cases hi' : i = m - 1
      · have e : cls W c0 i = insert x S := by
          ext v
          rw [mem_cls]
          constructor
          · rintro ⟨hv, hc⟩
            by_contra hn
            exact absurd (hlt v hv hn) (by omega)
          · intro hv
            refine ⟨?_, by rw [hin v hv, hi']⟩
            rcases mem_insert.1 hv with rfl | hv
            exacts [hxW, hSW hv]
        rw [e, card_insert_of_notMem hxS, hSk]
      · have e : cls W c0 i = cls (W \ insert x S) d i := by
          ext v
          rw [mem_cls, mem_cls, mem_sdiff]
          by_cases hv : v ∈ insert x S
          · rw [hin v hv]
            exact ⟨fun h => absurd h.2.symm hi', fun h => absurd hv h.1.2⟩
          · rw [hout v hv]; simp [hv]
        rw [e]
        exact hd3 i (by omega)
  obtain ⟨s0, hs0, hxs0⟩ := hxnb
  -- some other class contains no neighbour of `x`
  obtain ⟨i0, hi0, hi0nb⟩ : ∃ i0 < m - 1, ∀ w ∈ W \ insert x S, d w = i0 → ¬ F.Adj x w := by
    set N := (W \ insert x S).filter (F.Adj x) with hN
    have hN1 : N.card + 1 ≤ deg F W x := by
      have hsub : insert s0 N ⊆ W.filter (F.Adj x) := by
        refine insert_subset (mem_filter.2 ⟨hSW hs0, hxs0⟩) fun v hv => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨(mem_sdiff.1 h1).1, h2⟩
      have hn : s0 ∉ N := fun h =>
        (mem_sdiff.1 (mem_filter.1 h).1).2 (mem_insert_of_mem hs0)
      have := card_le_card hsub
      rw [card_insert_of_notMem hn] at this
      exact this
    have : (N.image d).card < (range (m - 1)).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨i0, hi, hni⟩ := exists_mem_notMem_of_card_lt_card this
    exact ⟨i0, mem_range.1 hi, fun w hw hdw hadj =>
      hni (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hadj⟩, hdw⟩)⟩
  -- the root colour is `r = m − 1`
  obtain ⟨r, hr⟩ : ∃ r, r = m - 1 := ⟨_, rfl⟩
  have hrm' : r < m := by omega
  have start : ∃ c, Rooted F W m k r S c := by
    set c0 : α → ℕ := fun v => if v ∈ S then r else if v = x then i0 else d v with hc0
    have hS0 : ∀ v ∈ S, c0 v = r := fun v hv => if_pos hv
    have hx0 : c0 x = i0 := by simp [hc0, hxS]
    have ho : ∀ v, v ∉ S → v ≠ x → c0 v = d v := fun v h1 h2 => by simp [hc0, h1, h2]
    have hR : ∀ v, v ∉ S → v ≠ x → v ∈ W → v ∈ W \ insert x S := fun v h1 h2 hv =>
      mem_sdiff.2 ⟨hv, by rw [mem_insert, not_or]; exact ⟨h2, h1⟩⟩
    have hlt : ∀ v ∈ W, v ∉ S → c0 v < r := fun v hv hvS => by
      by_cases hvx : v = x
      · rw [hvx, hx0]; omega
      · rw [ho v hvS hvx, hr]; exact hd1 v (hR v hvS hvx hv)
    have hcls : ∀ i, i ≠ r → cls W c0 i
        = if i = i0 then insert x (cls (W \ insert x S) d i) else cls (W \ insert x S) d i := by
      intro i hi
      ext v
      have hxn : x ∉ cls (W \ insert x S) d i := fun h =>
        (mem_sdiff.1 (mem_cls.1 h).1).2 (mem_insert_self _ _)
      have key : v ∈ cls W c0 i ↔ (v = x ∧ i = i0) ∨ v ∈ cls (W \ insert x S) d i := by
        rw [mem_cls, mem_cls, mem_sdiff, mem_insert, not_or]
        by_cases hvS : v ∈ S
        · rw [hS0 v hvS]
          have hvx : v ≠ x := fun e => hxS (e ▸ hvS)
          exact ⟨fun h => absurd h.2.symm hi,
            fun h => h.elim (fun h => absurd h.1 hvx) (fun h => absurd hvS h.1.2.2)⟩
        by_cases hvx : v = x
        · rw [hvx, hx0]
          exact ⟨fun h => Or.inl ⟨rfl, h.2.symm⟩,
            fun h => h.elim (fun h => ⟨hxW, h.2.symm⟩) (fun h => absurd rfl h.1.2.1)⟩
        rw [ho v hvS hvx]
        simp [hvS, hvx]
      rw [key]
      split_ifs with h
      · rw [mem_insert]; simp [h]
      · simp [h]
    refine ⟨c0, fun v hv => ?_, fun a ha b hb hab heq => ?_, ?_, i0, by omega, by omega, ?_, ?_⟩
    · by_cases hvS : v ∈ S
      · rw [hS0 v hvS]; omega
      · exact (hlt v hv hvS).trans hrm'
    · by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
      · exact hSind a haS b hbS hab
      · rw [hS0 a haS] at heq; exact absurd (hlt b hb hbS) (by omega)
      · rw [hS0 b hbS] at heq; exact absurd (hlt a ha haS) (by omega)
      · by_cases hax : a = x
        · have hbx : b ≠ x := fun e => hab.ne (hax.trans e.symm)
          rw [hax, hx0, ho b hbS hbx] at heq
          exact hi0nb b (hR b hbS hbx hb) heq.symm (hax ▸ hab)
        by_cases hbx : b = x
        · rw [hbx, hx0, ho a haS hax] at heq
          exact hi0nb a (hR a haS hax ha) heq (hbx ▸ hab.symm)
        rw [ho a haS hax, ho b hbS hbx] at heq
        exact hd2 a (hR a haS hax ha) b (hR b hbS hbx hb) hab heq
    · ext v
      rw [mem_cls]
      constructor
      · rintro ⟨hv, hc⟩
        by_contra hvS
        exact absurd (hlt v hv hvS) (by omega)
      · exact fun hv => ⟨hSW hv, hS0 v hv⟩
    · rw [hcls i0 (by omega), if_pos rfl, card_insert_of_notMem (fun h =>
        (mem_sdiff.1 (mem_cls.1 h).1).2 (mem_insert_self _ _)), hd3 i0 hi0]
    · intro i hi hir hii
      rw [hcls i hir, if_neg hii, hd3 i (by omega)]
  -- choose a rooted colouring with the largest number of accessible classes
  have hbound : ∀ c : α → ℕ, (Acc F W c m r).card ≤ m := fun c =>
    (card_filter_le _ _).trans (card_range m).le
  obtain ⟨c, hc, hmax⟩ : ∃ c, Rooted F W m k r S c ∧
      ∀ c', Rooted F W m k r S c' → (Acc F W c' m r).card ≤ (Acc F W c m r).card := by
    let P : ℕ → Prop := fun a => ∃ c, Rooted F W m k r S c ∧ (Acc F W c m r).card = a
    obtain ⟨c0, h0⟩ := start
    have hP : P (Nat.findGreatest P m) := Nat.findGreatest_spec (hbound c0) ⟨c0, h0, rfl⟩
    obtain ⟨c, hc, ha⟩ := hP
    exact ⟨c, hc, fun c' h' => ha ▸ Nat.le_findGreatest (hbound c') ⟨c', h', rfl⟩⟩
  obtain ⟨hcm, hcp, hcr, p, hpm, hpr, hpk, hik⟩ := hc
  set A := Acc F W c m r with hA
  have memA : ∀ i, i ∈ A ↔ i < m ∧ Relation.ReflTransGen (Arc F W c) i r := fun i => by
    rw [hA, Acc, mem_filter, mem_range]
  have arc_lt : ∀ i j, Arc F W c i j → i < m := fun i j ⟨_, u, hu, hcu, _⟩ => hcu ▸ hcm u hu
  have reachA : ∀ i, Relation.ReflTransGen (Arc F W c) i r → i ∈ A := by
    intro i hi
    refine (memA i).2 ⟨?_, hi⟩
    rcases Relation.ReflTransGen.cases_head hi with h | ⟨j, hj, _⟩
    · omega
    · exact arc_lt i j hj
  have hrA : r ∈ A := reachA r .refl
  have hAm : A ⊆ range m := by rw [hA]; exact filter_subset _ _
  -- the large class is not accessible
  have hpA : p ∉ A := by
    intro h
    obtain ⟨s, hsA⟩ := RA.of_reach ((memA p).1 h).2
    obtain ⟨c', h1, h2, h3, _⟩ := shift hcp hcm hsA
      (fun t ht => ((memA t).1 (reachA t (hsA.reach t ht))).1)
    refine hno ⟨c', h2, h1, fun i hi => ?_⟩
    have := h3 i
    by_cases hip : i = p
    · rw [if_pos hip, if_neg (show i ≠ r from hip ▸ hpr), hip, hpk] at this
      rw [hip]; omega
    by_cases hir : i = r
    · rw [if_neg hip, if_pos hir, hir, hcr] at this
      rw [hir]; omega
    · rw [if_neg hip, if_neg hir, hik i hi hir hip] at this
      omega
  set a := A.card with ha
  obtain ⟨q, hq⟩ : ∃ q, q = m - a := ⟨_, rfl⟩
  have ham : a ≤ m := hbound c
  have haq : q + a = m := by omega
  have ha1 : 1 ≤ a := card_pos.2 ⟨r, hrA⟩
  have hq1 : 1 ≤ q := by
    have : insert p A ⊆ range m := insert_subset (mem_range.2 hpm) hAm
    have := card_le_card this
    rw [card_insert_of_notMem hpA, card_range] at this
    omega
  set B := W.filter (fun v => c v ∉ A) with hB
  have memB : ∀ v, v ∈ B ↔ v ∈ W ∧ c v ∉ A := fun v => mem_filter
  have hBW : B ⊆ W := filter_subset _ _
  have hBcls : ∀ j ∈ range m \ A, cls B c j = cls W c j := by
    intro j hj
    ext v
    rw [mem_cls, mem_cls, memB]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ (mem_sdiff.1 hj).2⟩, h.2⟩⟩
  have hBcard : B.card = q * k + 1 := by
    have hp' : p ∈ range m \ A := mem_sdiff.2 ⟨mem_range.2 hpm, hpA⟩
    have h1 : B.card = ∑ j ∈ range m \ A, (cls B c j).card := by
      refine card_eq_sum_card_fiberwise (f := c) fun v hv => ?_
      obtain ⟨hvW, hvA⟩ := (memB v).1 hv
      exact mem_coe.2 (mem_sdiff.2 ⟨mem_range.2 (hcm v hvW), hvA⟩)
    have h2 : ∀ j ∈ range m \ A, (cls B c j).card = k + if j = p then 1 else 0 := by
      intro j hj
      rw [hBcls j hj]
      by_cases h : j = p
      · rw [if_pos h, h, hpk]
      · obtain ⟨hjm, hjA⟩ := mem_sdiff.1 hj
        rw [if_neg h, hik j (mem_range.1 hjm) (fun e => hjA (e ▸ hrA)) h, add_zero]
    rw [h1, sum_congr rfl h2, sum_add_distrib, sum_const, sum_ite_eq' _ p, if_pos hp',
      card_sdiff_of_subset hAm, card_range, smul_eq_mul, ← ha, ← hq]
  have hAS : ∀ v, c v ∉ A → v ∈ W → v ∉ S := by
    intro v hv _ hvS
    rw [← hcr] at hvS
    exact hv ((mem_cls.1 hvS).2 ▸ hrA)
  -- vertices of `B` have a neighbour in every accessible class
  have hBnb : ∀ y ∈ B, ∀ j ∈ A, ∃ w ∈ W, c w = j ∧ F.Adj y w := by
    intro y hy j hj
    obtain ⟨hyW, hyA⟩ := (memB y).1 hy
    by_contra h
    push Not at h
    exact hyA (reachA _ (((memA j).1 hj).2.head
      ⟨fun e => hyA (e ▸ hj), y, hyW, rfl, h⟩))
  -- the degree of a vertex splits into the classes of `A` and `B`
  set nb : α → ℕ → ℕ := fun y j => ((cls W c j).filter (F.Adj y)).card with hnb
  have nb_pos : ∀ y j, (∃ w ∈ W, c w = j ∧ F.Adj y w) → 1 ≤ nb y j := by
    rintro y j ⟨w, hw, hcw, hadj⟩
    exact card_pos.2 ⟨w, mem_filter.2 ⟨mem_cls.2 ⟨hw, hcw⟩, hadj⟩⟩
  have split : ∀ y, deg F W y = ∑ j ∈ A, nb y j + deg F B y := by
    intro y
    have h1 : deg F W y = ∑ j ∈ range m, nb y j := deg_eq_sum hcm y
    have h2 : deg F B y = ∑ j ∈ range m \ A, nb y j := by
      rw [deg_eq_sum (c := c) (m := m) (fun v hv => hcm v (hBW hv)) y,
        ← sum_sdiff hAm, sum_eq_zero (s := A), add_zero]
      · exact sum_congr rfl fun j hj => by rw [hBcls j hj]
      · intro j hj
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv
        obtain ⟨hvB, hcv⟩ := mem_cls.1 hv
        exact absurd (hcv ▸ hj) ((memB v).1 hvB).2
    rw [h1, h2, add_comm, sum_sdiff hAm]
  have hBdeg : ∀ y ∈ B, deg F B y + 1 ≤ q := by
    intro y hy
    obtain ⟨hyW, hyA⟩ := (memB y).1 hy
    have h1 := hdeg y hyW (hAS y hyA hyW)
    have h2 : a ≤ ∑ j ∈ A, nb y j := by
      rw [ha, card_eq_sum_ones]
      exact sum_le_sum fun j hj => nb_pos y j (hBnb y hy j hj)
    have := split y
    omega
  -- (†)
  have dagger : ∀ y ∈ B, ∃ d, Equit F (B.erase y) q k d := by
    intro y hy
    refine hs q (by omega) F (B.erase y) k ?_ fun v hv => ?_
    · rw [card_erase_of_mem hy, hBcard, Nat.add_sub_cancel, mul_comm]
    · have h1 : deg F (B.erase y) v ≤ deg F B v :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have := hBdeg v (mem_of_mem_erase hv)
      omega
  -- A1
  have ha2 : 2 ≤ a := by
    by_contra h
    have h1 : a = 1 := by omega
    obtain ⟨b, hb⟩ := card_eq_one.1 h1
    have hAr : A = {r} := by
      have : r = b := by rw [hb] at hrA; exact mem_singleton.1 hrA
      rw [hb, this]
    have hsub : B ⊆ S.biUnion fun s => W.filter (F.Adj s) := by
      intro y hy
      obtain ⟨w, hw, hcw, hadj⟩ := hBnb y hy r hrA
      exact mem_biUnion.2 ⟨w, hcr ▸ mem_cls.2 ⟨hw, hcw⟩,
        mem_filter.2 ⟨hBW hy, hadj.symm⟩⟩
    have h2 := (card_le_card hsub).trans card_biUnion_le
    have h3 : ∑ u ∈ S, (W.filter (F.Adj u)).card = ∑ s ∈ S, deg F W s := rfl
    have h4 : q = m - 1 := by omega
    rw [h3, hBcard, h4, mul_comm] at h2
    omega
  -- A2: terminal classes
  set Av : ℕ → ℕ → ℕ → Prop := fun U i j => Arc F W c i j ∧ i ≠ U ∧ j ≠ U with hAv
  set T : ℕ → Finset ℕ := fun U =>
    (A.erase U).filter (fun i => ¬ Relation.ReflTransGen (Av U) i r) with hT
  have memT : ∀ U i, i ∈ T U ↔ (i ≠ U ∧ i ∈ A) ∧ ¬ Relation.ReflTransGen (Av U) i r :=
    fun U i => by simp only [hT, mem_filter, mem_erase]
  have toArc : ∀ U i, Relation.ReflTransGen (Av U) i r →
      Relation.ReflTransGen (Arc F W c) i r :=
    fun U i h => rtg_mono (fun _ _ h => h.1) h
  have hTr : (T r).Nonempty := by
    have : (A.erase r).Nonempty := by
      rw [← card_pos, card_erase_of_mem hrA]; omega
    obtain ⟨i, hi⟩ := this
    obtain ⟨hir, hiA⟩ := mem_erase.1 hi
    refine ⟨i, (memT r i).2 ⟨⟨hir, hiA⟩, fun h => ?_⟩⟩
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨j, _, h⟩
    · exact hir h.symm
    · exact h.2.2 rfl
  obtain ⟨U, hU, hUmin⟩ := exists_min_image (A.filter fun U => (T U).Nonempty)
    (fun U => (T U).card) ⟨r, mem_filter.2 ⟨hrA, hTr⟩⟩
  obtain ⟨hUA, hUne⟩ := mem_filter.1 hU
  set A' := T U with hA'
  set t := A'.card with ht
  have ht1 : 1 ≤ t := card_pos.2 hUne
  have hA'A : A' ⊆ A := fun i hi => ((memT U i).1 hi).1.2
  have hA'r : ∀ w0 ∈ A', w0 ≠ r := by
    intro w0 h e
    obtain ⟨⟨h1, _⟩, h2⟩ := (memT U w0).1 h
    exact h2 (e ▸ .refl)
  have hA'p : ∀ w0 ∈ A', w0 ≠ p := fun w0 h e => hpA (e ▸ hA'A h)
  -- A2 (i)
  have A2i : ∀ z ∈ W, c z ∈ A' → ∀ X ∈ A, X ≠ U → X ∉ A' → ∃ w ∈ W, c w = X ∧ F.Adj z w := by
    intro z hz hzA X hX hXU hXA
    by_contra h
    push Not at h
    obtain ⟨⟨hzU, _⟩, hzr⟩ := (memT U (c z)).1 hzA
    have hXr : Relation.ReflTransGen (Av U) X r := by
      by_contra h'
      exact hXA ((memT U X).2 ⟨⟨hXU, hX⟩, h'⟩)
    exact hzr (hXr.head ⟨⟨fun e => hXA (by rw [← e]; exact hzA), z, hz, rfl, h⟩, hzU, hXU⟩)
  -- A2 (ii)
  have avoid : ∀ X, Relation.ReflTransGen (Av U) X r →
      Relation.ReflTransGen (fun i j => Arc F W c i j ∧ i ∉ A' ∧ j ∉ A') X r := by
    intro X h
    have notin : ∀ Y, Relation.ReflTransGen (Av U) Y r → Y ∉ A' := fun Y hY h =>
      ((memT U Y).1 h).2 hY
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head i j hij hj ih =>
      exact ih.head ⟨hij.1, notin _ (hj.head hij), notin _ hj⟩
  have hUA' : U ∉ A' := fun h => ((memT U U).1 h).1.1 rfl
  have avoidA' : ∀ X ∈ A, X ∉ A' →
      Relation.ReflTransGen (fun i j => Arc F W c i j ∧ i ∉ A' ∧ j ∉ A') X r := by
    intro X hX hXA
    by_cases hXU : X = U
    · rw [hXU]
      obtain ⟨s, hsU⟩ := RA.of_reach ((memA U).1 hUA).2
      cases hsU with
      | root => exact .refl
      | @step s' _ j hij hn h =>
        have hj : Relation.ReflTransGen (Av U) j r := by
          have h' : RA (Av U) r s' j := h.congr fun x hx y hy _ hxy =>
            ⟨hxy, fun e => hn (e ▸ hx), fun e => hn (e ▸ hy)⟩
          exact h'.reach j h'.start_mem
        have hjA' : j ∉ A' := fun h => ((memT U j).1 h).2 hj
        exact (avoid j hj).head ⟨hij, hUA', hjA'⟩
    · refine avoid X ?_
      by_contra h
      exact hXA ((memT U X).2 ⟨⟨hXU, hX⟩, h⟩)
  have A2ii : ∀ w0 ∈ A', ∀ X ∈ A, X ≠ w0 → Relation.ReflTransGen (Av w0) X r := by
    intro w0 hw0 X hX hXw
    have base : ∀ Y ∈ A, Y ∉ A' → Relation.ReflTransGen (Av w0) Y r := fun Y hY hYA =>
      rtg_mono (fun _ _ h =>
        ⟨h.1, fun e => h.2.1 (e ▸ hw0), fun e => h.2.2 (e ▸ hw0)⟩) (avoidA' Y hY hYA)
    have hsub : T w0 ⊆ A'.erase w0 := by
      intro Y hY
      obtain ⟨⟨hYw, hYA⟩, hYr⟩ := (memT w0 Y).1 hY
      exact mem_erase.2 ⟨hYw, by_contra fun h => hYr (base Y hYA h)⟩
    have hTw : T w0 = ∅ := by
      rcases (T w0).eq_empty_or_nonempty with h | h
      · exact h
      have h1 := hUmin w0 (mem_filter.2 ⟨hA'A hw0, h⟩)
      have h2 := card_le_card hsub
      rw [card_erase_of_mem hw0] at h2
      omega
    by_contra h
    have : X ∈ T w0 := (memT w0 X).2 ⟨⟨hXw, hX⟩, h⟩
    rw [hTw] at this
    exact notMem_empty _ this
  -- solo partners
  set Solo : α → α → Prop := fun z y =>
    y ∈ B ∧ z ∈ W ∧ F.Adj y z ∧ ∀ w ∈ W, c w = c z → F.Adj y w → w = z with hSolo
  -- A3
  have A3 : ∀ z y, Solo z y → c z ∈ A' → ∀ X ∈ A, X ≠ c z →
      ∃ w ∈ W, c w = X ∧ F.Adj z w := by
    intro z y ⟨hyB, hzW, hyz, huniq⟩ hzA X hX hXz
    by_contra hmov
    push Not at hmov
    obtain ⟨hyW, hyA⟩ := (memB y).1 hyB
    obtain ⟨w0, hw0⟩ : ∃ w0, w0 = c z := ⟨_, rfl⟩
    rw [← hw0] at hzA hXz huniq
    have hw0A := hA'A hzA
    obtain ⟨s, hsX⟩ := RA.of_reach (A2ii w0 hzA X hX hXz)
    have hsA : ∀ i ∈ s, i ∈ A := fun i hi => reachA i (toArc w0 i (hsX.reach i hi))
    have hws : w0 ∉ s := by
      intro h
      obtain ⟨s', _, h'⟩ := hsX.suffix w0 h
      cases h' with
      | root => exact hA'r _ hzA rfl
      | step hij _ _ => exact hij.2.1 rfl
    set c1 := Function.update (Function.update c z X) y w0 with hc1
    have hzy : z ≠ y := fun e => hyz.ne e.symm
    have c1y : c1 y = w0 := Function.update_self _ _ _
    have c1z : c1 z = X := by
      rw [hc1, Function.update_of_ne hzy, Function.update_self]
    have c1o : ∀ v, v ≠ y → v ≠ z → c1 v = c v := fun v h1 h2 => by
      rw [hc1, Function.update_of_ne h1, Function.update_of_ne h2]
    have hXw : X ≠ w0 := hXz
    have hcy : c y ≠ X := fun e => hyA (e ▸ hX)
    have p1 : Proper F W c1 := by
      intro u hu v hv huv
      have zcase : ∀ v ∈ W, F.Adj z v → c1 v ≠ X := by
        intro v hv hzv e
        by_cases hvy : v = y
        · rw [hvy, c1y] at e; exact hXw e.symm
        have hvz : v ≠ z := fun h => hzv.ne h.symm
        rw [c1o v hvy hvz] at e
        exact hmov v hv e hzv
      have ycase : ∀ v ∈ W, F.Adj y v → c1 v ≠ w0 := by
        intro v hv hyv e
        by_cases hvz : v = z
        · rw [hvz, c1z] at e; exact hXw e
        have hvy : v ≠ y := fun h => hyv.ne h.symm
        rw [c1o v hvy hvz] at e
        exact hvz (huniq v hv e hyv)
      by_cases huz : u = z
      · rw [huz, c1z]; exact fun e => zcase v hv (huz ▸ huv) e.symm
      by_cases hvz : v = z
      · rw [hvz, c1z]; exact zcase u hu (hvz ▸ huv.symm)
      by_cases huy : u = y
      · rw [huy, c1y]; exact fun e => ycase v hv (huy ▸ huv) e.symm
      by_cases hvy : v = y
      · rw [hvy, c1y]; exact ycase u hu (hvy ▸ huv.symm)
      rw [c1o u huy huz, c1o v hvy hvz]
      exact hcp u hu v hv huv
    have hXm : X < m := ((memA X).1 hX).1
    have m1 : ∀ v ∈ W, c1 v < m := by
      intro v hv
      by_cases hvy : v = y
      · rw [hvy, c1y]; exact ((memA w0).1 hw0A).1
      by_cases hvz : v = z
      · rw [hvz, c1z]; exact hXm
      rw [c1o v hvy hvz]; exact hcm v hv
    have RA1 : RA (Arc F W c1) r s X := by
      refine hsX.congr fun i hi j hj hjX hij => ?_
      obtain ⟨⟨hne, u, hu, hcu, hm⟩, _, _⟩ := hij
      have hiw : i ≠ w0 := fun e => hws (e ▸ hi)
      have hjw : j ≠ w0 := fun e => hws (e ▸ hj)
      have huy : u ≠ y := fun e => hyA (by rw [← e, hcu]; exact hsA i hi)
      have huz : u ≠ z := fun e => hiw (by rw [← hcu, e, ← hw0])
      refine ⟨hne, u, hu, by rw [c1o u huy huz, hcu], fun w hw hcw => ?_⟩
      have hwz : w ≠ z := fun e => by rw [e, c1z] at hcw; exact hjX hcw.symm
      have hwy : w ≠ y := fun e => by rw [e, c1y] at hcw; exact hjw hcw.symm
      rw [c1o w hwy hwz] at hcw
      exact hm w hw hcw
    obtain ⟨c2, p2, m2, hcard, hout, hin, _⟩ :=
      shift p1 m1 RA1 (fun i hi => ((memA i).1 (hsA i hi)).1)
    have inA : ∀ v, c1 v ∈ A ↔ c2 v ∈ A := by
      intro v
      by_cases h : c1 v ∈ s
      · exact iff_of_true (hsA _ h) (hsA _ (hin v h))
      · rw [hout v h]
    have c1A : ∀ v ∈ W, (c1 v ∉ A ↔ v ∈ B.erase y) := by
      intro v hv
      rw [mem_erase, memB]
      by_cases hvy : v = y
      · rw [hvy, c1y]; exact iff_of_false (not_not.2 hw0A) (fun h => h.1 rfl)
      by_cases hvz : v = z
      · rw [hvz, c1z, ← hw0]
        exact iff_of_false (not_not.2 hX) (fun h => h.2.2 hw0A)
      rw [c1o v hvy hvz]; simp [hvy, hv]
    -- the sizes of the accessible classes
    have c1card : ∀ j ∈ A, (cls W c1 j).card = (cls W c j).card + if j = X then 1 else 0 := by
      intro j hj
      have hjy : c y ≠ j := fun e => hyA (e ▸ hj)
      by_cases hjX : j = X
      · have e : cls W c1 j = insert z (cls W c j) := by
          ext v
          rw [mem_insert, mem_cls, mem_cls]
          by_cases hvz : v = z
          · rw [hvz, c1z, hjX]; simp [hzW]
          by_cases hvy : v = y
          · rw [hvy, c1y]
            exact ⟨fun h => absurd (h.2.trans hjX).symm hXw,
              fun h => h.elim (fun h => absurd h hzy.symm) (fun h => absurd h.2 hjy)⟩
          rw [c1o v hvy hvz]; simp [hvz]
        have hn : z ∉ cls W c j := fun h => hXw (by rw [← hjX, ← (mem_cls.1 h).2, ← hw0])
        rw [e, card_insert_of_notMem hn, if_pos hjX]
      by_cases hjw : j = w0
      · have e : cls W c1 j = insert y ((cls W c j).erase z) := by
          ext v
          rw [mem_insert, mem_erase, mem_cls, mem_cls]
          by_cases hvy : v = y
          · rw [hvy, c1y, hjw]; simp [hyW]
          by_cases hvz : v = z
          · rw [hvz, c1z]
            exact ⟨fun h => absurd h.2.symm hjX,
              fun h => h.elim (fun h => absurd h hzy) (fun h => absurd rfl h.1)⟩
          rw [c1o v hvy hvz]; simp [hvy, hvz]
        have hz : z ∈ cls W c j := mem_cls.2 ⟨hzW, by rw [hjw, hw0]⟩
        have hn : y ∉ (cls W c j).erase z := fun h =>
          hjy (mem_cls.1 (mem_of_mem_erase h)).2
        rw [e, card_insert_of_notMem hn, card_erase_add_one hz, if_neg hjX, add_zero]
      · have e : cls W c1 j = cls W c j := by
          ext v
          rw [mem_cls, mem_cls]
          by_cases hvy : v = y
          · rw [hvy, c1y]
            exact ⟨fun h => absurd h.2.symm hjw, fun h => absurd h.2 hjy⟩
          by_cases hvz : v = z
          · rw [hvz, c1z, ← hw0]
            exact ⟨fun h => absurd h.2.symm hjX, fun h => absurd h.2.symm hjw⟩
          rw [c1o v hvy hvz]
        rw [e, if_neg hjX, add_zero]
    have c2card : ∀ j ∈ A, (cls W c2 j).card = k := by
      intro j hj
      have h1 := hcard j
      rw [c1card j hj] at h1
      have hjm := ((memA j).1 hj).1
      have hjp : j ≠ p := fun e => hpA (e ▸ hj)
      by_cases hjr : j = r
      · rw [if_pos hjr, hjr, hcr] at h1
        rw [hjr]
        omega
      · rw [if_neg hjr, hik j hjm hjr hjp] at h1
        omega
    obtain ⟨d, hdm, hdp, hdk⟩ := dagger y hyB
    have eY : ∀ v ∈ W, (v ∈ B.erase y ↔ c2 v ∉ A) := fun v hv => by
      rw [← c1A v hv, not_iff_not]; exact inA v
    have hsub : B.erase y ⊆ W := (erase_subset _ _).trans hBW
    obtain ⟨c3, e, he, hesurj, m3, p3, _, hJ, hN⟩ := glue (W := W) (m := m) (q := q) (J := A)
      (Y := B.erase y) (cA := c2) (d := d) hsub hAm (by omega)
      (fun u hu v hv => p2 u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1)
      (fun v hv => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
        exact by_contra fun h => h2 ((eY v h1).2 h)) hdp hdm
    refine hno ⟨c3, m3, p3, fun i hi => ?_⟩
    by_cases hiA : i ∈ A
    · have : cls (W \ B.erase y) c2 i = cls W c2 i := by
        ext v
        rw [mem_cls, mem_cls, mem_sdiff]
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hv => ?_⟩, h.2⟩⟩
        exact (eY v h.1).1 hv (h.2 ▸ hiA)
      rw [hJ i hiA, this, c2card i hiA]
    · obtain ⟨n, hn, rfl⟩ := hesurj i hi hiA
      rw [hN n hn, hdk n hn]
  -- degrees into `B`
  have hBz : ∀ z ∈ W, c z ∈ A' → ∀ y, Solo z y → deg F B z ≤ q := by
    intro z hz hzA y hy
    have hzS : z ∉ S := fun h => by
      rw [← hcr] at h
      exact hA'r _ hzA (mem_cls.1 h).2
    have h1 := hdeg z hz hzS
    have h2 : a - 1 ≤ ∑ j ∈ A, nb z j := by
      have : (A.erase (c z)).card ≤ ∑ j ∈ A.erase (c z), nb z j := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun j hj => by
          obtain ⟨hjz, hjA⟩ := mem_erase.1 hj
          exact nb_pos z j (A3 z y hy hzA j hjA hjz)
      rw [card_erase_of_mem (hA'A hzA)] at this
      exact this.trans (sum_le_sum_of_subset (erase_subset _ _))
    have := split z
    omega
  -- A4
  have A4 : q < t := by
    obtain ⟨w0, hw0⟩ := hUne
    have hw0A := hA'A hw0
    set V := cls W c w0 with hV
    have hVk : V.card = k := hik w0 ((memA w0).1 hw0A).1 (hA'r w0 hw0) (hA'p w0 hw0)
    set P := V.filter (fun z => ∃ y, Solo z y) with hP
    set R := V.filter (fun z => ¬ ∃ y, Solo z y) with hR
    have hPR : P.card + R.card = k := by
      rw [hP, hR, card_filter_add_card_filter_not, hVk]
    set BP := B.filter (fun y => ∃ z ∈ P, F.Adj y z) with hBP
    set BR := B.filter (fun y => ¬ ∃ z ∈ P, F.Adj y z) with hBR
    have hBB : BP.card + BR.card = q * k + 1 := by
      rw [hBP, hBR, card_filter_add_card_filter_not, hBcard]
    have h1 : BP.card ≤ P.card * q := by
      have hsub : BP ⊆ P.biUnion fun z => B.filter (F.Adj z) := by
        intro y hy
        obtain ⟨hyB, z, hz, hadj⟩ := mem_filter.1 hy
        exact mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨hyB, hadj.symm⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun z hz => ?_)
      obtain ⟨hzV, y, hy⟩ := mem_filter.1 hz
      obtain ⟨hzW, hcz⟩ := mem_cls.1 hzV
      exact hBz z hzW (hcz ▸ hw0) y hy
    have h2 : BR.card * 2 ≤ ∑ y ∈ BR, (R.filter (F.Adj y)).card := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun y hy => ?_
      obtain ⟨hyB, hyP⟩ := mem_filter.1 hy
      obtain ⟨w, hwW, hcw, hadj⟩ := hBnb y hyB w0 hw0A
      have inR : ∀ v ∈ W, c v = w0 → F.Adj y v → v ∈ R.filter (F.Adj y) := by
        intro v hv hcv hyv
        have hvV : v ∈ V := mem_cls.2 ⟨hv, hcv⟩
        exact mem_filter.2 ⟨mem_filter.2 ⟨hvV, fun h => hyP ⟨v, mem_filter.2 ⟨hvV, h⟩, hyv⟩⟩,
          hyv⟩
      by_contra hlt
      have hle : (R.filter (F.Adj y)).card ≤ 1 := by omega
      have hsolo : Solo w y := by
        refine ⟨hyB, hwW, hadj, fun v hv hcv hyv => ?_⟩
        exact card_le_one.1 hle v (inR v hv (hcv.trans hcw) hyv) w (inR w hwW hcw hadj)
      have hwV : w ∈ V := mem_cls.2 ⟨hwW, hcw⟩
      exact hyP ⟨w, mem_filter.2 ⟨hwV, y, hsolo⟩, hadj⟩
    have h3 : ∑ y ∈ BR, (R.filter (F.Adj y)).card ≤ R.card * (q + t) := by
      rw [sum_nb_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun z hz => ?_
      have h4 : (BR.filter (F.Adj z)).card ≤ deg F B z :=
        card_le_card (filter_subset_filter _ (filter_subset _ _))
      obtain ⟨hzV, _⟩ := mem_filter.1 hz
      obtain ⟨hzW, hcz⟩ := mem_cls.1 hzV
      have hzA : c z ∈ A' := hcz ▸ hw0
      have hzS : z ∉ S := fun h => by
        rw [← hcr] at h
        exact hA'r _ hzA (mem_cls.1 h).2
      have h5 := hdeg z hzW hzS
      have h6 : a - (t + 1) ≤ ∑ j ∈ A, nb z j := by
        have hsub : insert U A' ⊆ A := insert_subset hUA hA'A
        have : (A \ insert U A').card ≤ ∑ j ∈ A \ insert U A', nb z j := by
          rw [card_eq_sum_ones]
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hjA, hjn⟩ := mem_sdiff.1 hj
          rw [mem_insert, not_or] at hjn
          exact nb_pos z j (A2i z hzW hzA j hjA hjn.1 hjn.2)
        rw [card_sdiff_of_subset hsub, card_insert_of_notMem hUA'] at this
        exact this.trans (sum_le_sum_of_subset sdiff_subset)
      have := split z
      omega
    by_contra hlt
    have htq : t ≤ q := by omega
    have h7 : R.card * (q + t) ≤ R.card * (q + q) := Nat.mul_le_mul_left _ (by omega)
    have h8 : q * k = q * P.card + q * R.card := by rw [← hPR, mul_add]
    have h9 : R.card * (q + q) = q * R.card + q * R.card := by ring
    have h10 : P.card * q = q * P.card := mul_comm _ _
    omega
  -- A5
  set Sy : α → Finset α := fun y => W.filter (fun z => c z ∈ A' ∧ Solo z y) with hSy
  have A5 : ∀ y ∈ B, t + 1 + deg F B y ≤ (Sy y).card + q := by
    intro y hy
    obtain ⟨hyW, hyA⟩ := (memB y).1 hy
    have h1 := hdeg y hyW (hAS y hyA hyW)
    have h2 : (a - t) ≤ ∑ j ∈ A \ A', nb y j := by
      have : (A \ A').card ≤ ∑ j ∈ A \ A', nb y j := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun j hj => nb_pos y j (hBnb y hy j (mem_sdiff.1 hj).1)
      rwa [card_sdiff_of_subset hA'A] at this
    have h3 : t * 2 ≤ ∑ j ∈ A', nb y j + (Sy y).card := by
      have hfib : (Sy y).card = ∑ j ∈ A', ((Sy y).filter fun z => c z = j).card :=
        card_eq_sum_card_fiberwise (f := c) fun z hz => mem_coe.2 (mem_filter.1 hz).2.1
      rw [hfib, ← sum_add_distrib, ht, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj => ?_
      obtain ⟨w, hwW, hcw, hadj⟩ := hBnb y hy j (hA'A hj)
      have h1 : 1 ≤ nb y j := nb_pos y j ⟨w, hwW, hcw, hadj⟩
      by_contra hlt
      have hnb1 : ((cls W c j).filter (F.Adj y)).card ≤ 1 := by
        change nb y j ≤ 1
        omega
      have hsolo : Solo w y := by
        refine ⟨hy, hwW, hadj, fun v hv hcv hyv => ?_⟩
        exact card_le_one.1 hnb1 v (mem_filter.2 ⟨mem_cls.2 ⟨hv, hcv.trans hcw⟩, hyv⟩) w
          (mem_filter.2 ⟨mem_cls.2 ⟨hwW, hcw⟩, hadj⟩)
      have : 1 ≤ ((Sy y).filter fun z => c z = j).card :=
        card_pos.2 ⟨w, mem_filter.2 ⟨mem_filter.2 ⟨hwW, hcw ▸ hj, hsolo⟩, hcw⟩⟩
      omega
    have h4 := sum_sdiff (f := nb y) hA'A
    have h5 := split y
    have h6 : t ≤ a := card_le_card hA'A
    omega
  -- A6
  set Z := W.filter (fun z => c z ∈ A' ∧ ∃ y, Solo z y) with hZ
  set SZ : α → Finset α := fun z => B.filter (fun y => Solo z y) with hSZ
  have A6 : ∃ z ∈ Z, ∃ y1 ∈ SZ z, ∃ y2 ∈ SZ z, y1 ≠ y2 ∧ ¬ F.Adj y1 y2 := by
    by_contra hcl
    push Not at hcl
    have SZpos : ∀ z ∈ Z, 0 < (SZ z).card := by
      intro z hz
      obtain ⟨_, _, y, hy⟩ := mem_filter.1 hz
      exact card_pos.2 ⟨y, mem_filter.2 ⟨hy.1, hy⟩⟩
    have hZc : Z.card ≤ t * k := by
      have hsub : Z ⊆ A'.biUnion fun j => cls W c j := by
        intro z hz
        obtain ⟨hzW, hzA, _⟩ := mem_filter.1 hz
        exact mem_biUnion.2 ⟨c z, hzA, mem_cls.2 ⟨hzW, rfl⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun j hj => ?_)
      exact (hik j ((memA j).1 (hA'A hj)).1 (hA'r j hj) (hA'p j hj)).le
    have total : ∑ z ∈ Z, ∑ _y ∈ SZ z, (q : ℚ) / (SZ z).card = Z.card * q := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun z hz => ?_
      have : ((SZ z).card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (SZpos z hz).ne'
      rw [sum_const, nsmul_eq_mul]
      field_simp
    have swap : ∑ z ∈ Z, ∑ _y ∈ SZ z, (q : ℚ) / (SZ z).card
        = ∑ y ∈ B, ∑ z ∈ Sy y, (q : ℚ) / (SZ z).card := by
      refine sum_comm' fun z y => ?_
      simp only [hZ, hSZ, hSy, mem_filter]
      constructor
      · rintro ⟨⟨hz, hzA, _⟩, hy, hs⟩; exact ⟨⟨hz, hzA, hs⟩, hy⟩
      · rintro ⟨⟨hz, hzA, hs⟩, hy⟩; exact ⟨⟨hz, hzA, y, hs⟩, hy, hs⟩
    have each : ∀ y ∈ B, (t : ℚ) ≤ ∑ z ∈ Sy y, (q : ℚ) / (SZ z).card := by
      intro y hy
      have h5 := A5 y hy
      have hne : (Sy y).Nonempty := card_pos.1 (by omega)
      obtain ⟨z0, hz0, hz0max⟩ := exists_max_image (Sy y) (fun z => (SZ z).card) hne
      set C := (SZ z0).card with hC
      have mem_SZ : ∀ z ∈ Sy y, y ∈ SZ z := fun z hz =>
        mem_filter.2 ⟨hy, (mem_filter.1 hz).2.2⟩
      have hC1 : 1 ≤ C := card_pos.2 ⟨y, mem_SZ z0 hz0⟩
      have hz0Z : z0 ∈ Z := by
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz0
        exact mem_filter.2 ⟨h1, h2, y, h3⟩
      have hCd : C ≤ deg F B y + 1 := by
        have hsub : (SZ z0).erase y ⊆ B.filter (F.Adj y) := by
          intro y' hy'
          obtain ⟨hne', hy'⟩ := mem_erase.1 hy'
          exact mem_filter.2 ⟨(mem_filter.1 hy').1,
            hcl z0 hz0Z y (mem_SZ z0 hz0) y' hy' hne'.symm⟩
        have h1 : ((SZ z0).erase y).card ≤ deg F B y := card_le_card hsub
        rw [card_erase_of_mem (mem_SZ z0 hz0)] at h1
        omega
      have hCq : C ≤ q := hCd.trans (hBdeg y hy)
      have h1 : ((Sy y).card : ℚ) * (q / C) ≤ ∑ z ∈ Sy y, (q : ℚ) / (SZ z).card := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun z hz => ?_
        have hpos : 0 < (SZ z).card := card_pos.2 ⟨y, mem_SZ z hz⟩
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 hpos)
          (Nat.cast_le.2 (hz0max z hz))
      refine le_trans ?_ h1
      have h2 : t + C ≤ (Sy y).card + q := by omega
      have h2' : (t : ℚ) + C ≤ (Sy y).card + q := by exact_mod_cast h2
      have hCq' : (C : ℚ) ≤ q := by exact_mod_cast hCq
      have htq' : (q : ℚ) ≤ t := by exact_mod_cast A4.le
      have hCpos : (0 : ℚ) < C := by exact_mod_cast hC1
      rw [mul_div_assoc', le_div_iff₀ hCpos]
      nlinarith [mul_nonneg (sub_nonneg.2 htq') (sub_nonneg.2 hCq'),
        mul_nonneg (sub_nonneg.2 h2') (Nat.cast_nonneg (α := ℚ) q)]
    have h1 : (B.card : ℚ) * t ≤ Z.card * q := by
      rw [← total, swap, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum each
    have h2 : B.card * t ≤ Z.card * q := by exact_mod_cast h1
    have h3 : Z.card * q ≤ t * k * q := Nat.mul_le_mul_right _ hZc
    have h4 : B.card * t = t * k * q + t := by rw [hBcard]; ring
    omega
  -- A7
  obtain ⟨z, hz, y1, hy1, y2, hy2, h12, hnadj⟩ := A6
  obtain ⟨hzW, hzA, _⟩ := mem_filter.1 hz
  obtain ⟨hy1B, hs1⟩ := mem_filter.1 hy1
  obtain ⟨hy2B, hs2⟩ := mem_filter.1 hy2
  obtain ⟨hy1W, hy1A⟩ := (memB y1).1 hy1B
  obtain ⟨hy2W, hy2A⟩ := (memB y2).1 hy2B
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = c z := ⟨_, rfl⟩
  have hzA' : w0 ∈ A' := hw0 ▸ hzA
  have hw0A := hA'A hzA'
  have hzB : z ∉ B := fun h => ((memB z).1 h).2 (hw0 ▸ hw0A)
  obtain ⟨d, hdm, hdp, hdk⟩ := dagger y1 hy1B
  obtain ⟨n, hn, hnz⟩ : ∃ n < q, ∀ w ∈ B.erase y1, d w = n → ¬ F.Adj z w := by
    set N := (B.erase y1).filter (F.Adj z) with hN
    have h1 : N.card + 1 ≤ deg F B z := by
      have hn : y1 ∉ N := fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl
      have hsub : insert y1 N ⊆ B.filter (F.Adj z) := insert_subset
        (mem_filter.2 ⟨hy1B, hs1.2.2.1.symm⟩) (filter_subset_filter _ (erase_subset _ _))
      have := card_le_card hsub
      rw [card_insert_of_notMem hn] at this
      exact this
    have h2 := hBz z hzW hzA y1 hs1
    have : (N.image d).card < (range q).card := by
      rw [card_range]; exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨n, hn, hnn⟩ := exists_mem_notMem_of_card_lt_card this
    exact ⟨n, mem_range.1 hn, fun w hw hdw hadj =>
      hnn (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hadj⟩, hdw⟩)⟩
  set Y := insert z (B.erase y1) with hY
  set d' := Function.update d z n with hd'
  set cA := Function.update c y1 w0 with hcA
  have hzY : z ∉ B.erase y1 := fun h => hzB (mem_of_mem_erase h)
  have d'z : d' z = n := Function.update_self _ _ _
  have d'o : ∀ v ∈ B.erase y1, d' v = d v := fun v hv =>
    Function.update_of_ne (fun (e : v = z) => hzY (e ▸ hv)) _ _
  have hYW : Y ⊆ W := insert_subset hzW ((erase_subset _ _).trans hBW)
  have cAy : cA y1 = w0 := Function.update_self _ _ _
  have cAo : ∀ v, v ≠ y1 → cA v = c v := fun v h => Function.update_of_ne h _ _
  have outY : ∀ v, v ∈ W \ Y → v = y1 ∨ (v ≠ y1 ∧ v ≠ z ∧ c v ∈ A) := by
    intro v hv
    obtain ⟨hvW, hvY⟩ := mem_sdiff.1 hv
    rw [hY, mem_insert, not_or, mem_erase, memB] at hvY
    by_cases h : v = y1
    · exact Or.inl h
    · exact Or.inr ⟨h, hvY.1, by_contra fun hn => hvY.2 ⟨h, hvW, hn⟩⟩
  have pA : Proper F (W \ Y) cA := by
    have ycase : ∀ v ∈ W \ Y, F.Adj y1 v → cA v ≠ w0 := by
      intro v hv hadj e
      rcases outY v hv with h | ⟨h1, h2, _⟩
      · exact hadj.ne h.symm
      rw [cAo v h1] at e
      exact h2 (hs1.2.2.2 v (mem_sdiff.1 hv).1 (e.trans hw0) hadj)
    intro u hu v hv huv
    by_cases huy : u = y1
    · rw [huy, cAy]; exact fun e => ycase v hv (huy ▸ huv) e.symm
    by_cases hvy : v = y1
    · rw [hvy, cAy]; exact ycase u hu (hvy ▸ huv.symm)
    rw [cAo u huy, cAo v hvy]
    exact hcp u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1 huv
  have pd : Proper F Y d' := by
    have zcase : ∀ v ∈ Y, F.Adj z v → d' v ≠ n := by
      intro v hv hadj e
      rcases mem_insert.1 hv with h | h
      · exact hadj.ne h.symm
      rw [d'o v h] at e
      exact hnz v h e hadj
    intro u hu v hv huv
    by_cases huz : u = z
    · rw [huz, d'z]; exact fun e => zcase v hv (huz ▸ huv) e.symm
    by_cases hvz : v = z
    · rw [hvz, d'z]; exact zcase u hu (hvz ▸ huv.symm)
    have hu' := (mem_insert.1 hu).resolve_left huz
    have hv' := (mem_insert.1 hv).resolve_left hvz
    rw [d'o u hu', d'o v hv']
    exact hdp u hu' v hv' huv
  have d'q : ∀ v ∈ Y, d' v < q := by
    intro v hv
    rcases mem_insert.1 hv with h | h
    · rw [h, d'z]; exact hn
    · rw [d'o v h]; exact hdm v h
  have cAJ : ∀ v ∈ W \ Y, cA v ∈ A := by
    intro v hv
    rcases outY v hv with h | ⟨h1, _, h3⟩
    · rw [h, cAy]; exact hw0A
    · rw [cAo v h1]; exact h3
  obtain ⟨c2, e, he, hesurj, m2, p2, hcY, hJ, hN⟩ := glue (W := W) (m := m) (q := q) (J := A)
    (Y := Y) (cA := cA) (d := d') hYW hAm (by omega) pA cAJ pd d'q
  -- the classes of the new colouring
  have same : ∀ j ∈ A, j ≠ w0 → cls W c2 j = cls W c j := by
    intro j hj hjw
    rw [hJ j hj]
    ext v
    rw [mem_cls, mem_cls]
    constructor
    · rintro ⟨hv, hcv⟩
      rcases outY v hv with h | ⟨h1, _, _⟩
      · rw [h, cAy] at hcv; exact absurd hcv.symm hjw
      · rw [cAo v h1] at hcv; exact ⟨(mem_sdiff.1 hv).1, hcv⟩
    · rintro ⟨hv, hcv⟩
      have h1 : v ≠ y1 := fun h => hy1A (by rw [← h, hcv]; exact hj)
      have h2 : v ≠ z := fun h => hjw (by rw [← hcv, h, ← hw0])
      refine ⟨mem_sdiff.2 ⟨hv, ?_⟩, by rw [cAo v h1, hcv]⟩
      rw [hY, mem_insert, not_or, mem_erase, memB]
      exact ⟨h2, fun h => h.2.2 (hcv ▸ hj)⟩
  have neww : cls W c2 w0 = insert y1 ((cls W c w0).erase z) := by
    rw [hJ w0 hw0A]
    ext v
    rw [mem_insert, mem_erase, mem_cls, mem_cls]
    constructor
    · rintro ⟨hv, hcv⟩
      rcases outY v hv with h | ⟨h1, h2, _⟩
      · exact Or.inl h
      · rw [cAo v h1] at hcv; exact Or.inr ⟨h2, (mem_sdiff.1 hv).1, hcv⟩
    · rintro (h | ⟨h2, hv, hcv⟩)
      · refine ⟨mem_sdiff.2 ⟨h ▸ hy1W, ?_⟩, by rw [h, cAy]⟩
        rw [hY, h, mem_insert, not_or, mem_erase]
        exact ⟨fun e => hzB (e ▸ hy1B), fun h => h.1 rfl⟩
      · have h1 : v ≠ y1 := fun h => hy1A (by rw [← h, hcv]; exact hw0A)
        refine ⟨mem_sdiff.2 ⟨hv, ?_⟩, by rw [cAo v h1, hcv]⟩
        rw [hY, mem_insert, not_or, mem_erase, memB]
        exact ⟨h2, fun h => h.2.2 (hcv ▸ hw0A)⟩
  have newY : ∀ n' < q, (cls Y d' n').card = k + if n' = n then 1 else 0 := by
    intro n' hn'
    have h1 : cls (B.erase y1) d' n' = cls (B.erase y1) d n' := by
      ext v
      rw [mem_cls, mem_cls]
      exact and_congr_right fun hv => by rw [d'o v hv]
    have h2 : cls Y d' n'
        = if n' = n then insert z (cls (B.erase y1) d' n') else cls (B.erase y1) d' n' := by
      unfold cls
      rw [hY, filter_insert, d'z]
      by_cases h : n' = n
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [h2]
    by_cases h : n' = n
    · rw [if_pos h, if_pos h, card_insert_of_notMem (fun h => hzY (mem_cls.1 h).1), h1,
        hdk n' hn']
    · rw [if_neg h, if_neg h, h1, hdk n' hn', add_zero]
  have hw0r : w0 ≠ r := hA'r w0 hzA'
  have rooted2 : Rooted F W m k r S c2 := by
    refine ⟨m2, p2, ?_, e n, (he n hn).1, fun h => (he n hn).2 (h ▸ hrA), ?_, ?_⟩
    · rw [same r hrA hw0r.symm, hcr]
    · rw [hN n hn, newY n hn, if_pos rfl]
    · intro i hi hir hin
      by_cases hiA : i ∈ A
      · by_cases hiw : i = w0
        · rw [hiw, neww]
          have hz' : z ∈ cls W c w0 := mem_cls.2 ⟨hzW, hw0.symm⟩
          have hn' : y1 ∉ (cls W c w0).erase z := fun h =>
            hy1A (by rw [(mem_cls.1 (mem_of_mem_erase h)).2]; exact hw0A)
          rw [card_insert_of_notMem hn', card_erase_add_one hz']
          exact hik w0 ((memA w0).1 hw0A).1 hw0r (hA'p w0 hzA')
        · rw [same i hiA hiw]
          exact hik i hi hir (fun h => hpA (h ▸ hiA))
      · obtain ⟨n', hn', rfl⟩ := hesurj i hi hiA
        rw [hN n' hn', newY n' hn', if_neg (fun h => hin (by rw [h])), add_zero]
  -- at least one more class is accessible in the new colouring
  have samecol : ∀ j ∈ A, j ≠ w0 → ∀ v ∈ W, (c2 v = j ↔ c v = j) := by
    intro j hj hjw v hv
    have h := Finset.ext_iff.1 (same j hj hjw) v
    rw [mem_cls, mem_cls] at h
    exact ⟨fun e => (h.1 ⟨hv, e⟩).2, fun e => (h.2 ⟨hv, e⟩).2⟩
  have keep : ∀ X, Relation.ReflTransGen (Av w0) X r →
      Relation.ReflTransGen (Arc F W c2) X r := by
    intro X h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head i j hij hj ih =>
      obtain ⟨⟨hne, u, hu, hcu, hm⟩, hiw, hjw⟩ := hij
      have hjA : j ∈ A := reachA j (toArc w0 j hj)
      have hiA : i ∈ A := reachA i ((toArc w0 j hj).head ⟨hne, u, hu, hcu, hm⟩)
      refine ih.head ⟨hne, u, hu, (samecol i hiA hiw u hu).2 hcu, fun w hw hcw => ?_⟩
      exact hm w hw ((samecol j hjA hjw w hw).1 hcw)
  have acc_w0 : Relation.ReflTransGen (Arc F W c2) w0 r := by
    obtain ⟨s, hsw⟩ := RA.of_reach ((memA w0).1 hw0A).2
    cases hsw with
    | root => exact absurd rfl hw0r
    | @step s' _ j hij hn' h =>
      obtain ⟨hne, u, hu, hcu, hm⟩ := hij
      have hj : Relation.ReflTransGen (Arc F W c) j r := h.reach j h.start_mem
      have hjA := reachA j hj
      have huz : u ≠ z := by
        intro e
        obtain ⟨w, hw, hcw, hadj⟩ := A3 z y1 hs1 hzA j hjA (by rw [← hw0]; exact hne.symm)
        exact hm w hw hcw (e ▸ hadj)
      have huy : u ≠ y1 := fun h => hy1A (by rw [← h, hcu]; exact hw0A)
      have hu2 : c2 u = w0 := by
        have : u ∈ cls W c2 w0 := by
          rw [neww]
          exact mem_insert_of_mem (mem_erase.2 ⟨huz, mem_cls.2 ⟨hu, hcu⟩⟩)
        exact (mem_cls.1 this).2
      refine (keep j (A2ii w0 hzA' j hjA hne.symm)).head
        ⟨hne, u, hu, hu2, fun w hw hcw => ?_⟩
      exact hm w hw ((samecol j hjA hne.symm w hw).1 hcw)
  have hy2Y : y2 ∈ Y := mem_insert_of_mem (mem_erase.2 ⟨h12.symm, hy2B⟩)
  set b := c2 y2 with hb
  have hbA : b ∉ A := by
    rw [hb, hcY y2 hy2Y]; exact (he _ (d'q y2 hy2Y)).2
  have acc_b : Relation.ReflTransGen (Arc F W c2) b r := by
    refine acc_w0.head ⟨fun h => hbA (h ▸ hw0A), y2, hy2W, rfl, fun w hw hcw hadj => ?_⟩
    have : w ∈ cls W c2 w0 := mem_cls.2 ⟨hw, hcw⟩
    rw [neww, mem_insert, mem_erase, mem_cls] at this
    rcases this with h | ⟨h1, _, h2⟩
    · exact hnadj (h ▸ hadj.symm)
    · exact h1 (hs2.2.2.2 w hw (h2.trans hw0) hadj)
  have hsub : insert b A ⊆ Acc F W c2 m r := by
    refine insert_subset ?_ fun j hj => ?_
    · exact mem_filter.2 ⟨mem_range.2 (m2 y2 hy2W), acc_b⟩
    refine mem_filter.2 ⟨hAm hj, ?_⟩
    by_cases hjw : j = w0
    · rw [hjw]; exact acc_w0
    · exact keep j (A2ii w0 hzA' j hj hjw)
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hbA] at h1
  have h2 := hmax c2 rooted2
  omega

/-- **Hajnal–Szemerédi**, for every number of colours -/
theorem hs_all (α : Type*) (m : ℕ) : HS α m := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro F W k hW hdeg
    induction h : ∑ v ∈ W, deg F W v using Nat.strong_induction_on generalizing F with
    | _ e ih =>
      by_cases hedge : ∃ u ∈ W, ∃ x ∈ W, F.Adj u x
      swap
      · -- no edges: split `W` arbitrarily
        push Not at hedge
        have hc : Fintype.card W = Fintype.card (Fin m × Fin k) := by
          rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hW,
            mul_comm]
        let f := Fintype.equivOfCardEq hc
        let c : α → ℕ := fun v => if h : v ∈ W then (f ⟨v, h⟩).1 else 0
        have hcv : ∀ v (hv : v ∈ W), c v = (f ⟨v, hv⟩).1 := fun v hv => dif_pos hv
        refine ⟨c, fun v hv => ?_, fun u hu v hv huv => absurd huv (hedge u hu v hv),
          fun i hi => ?_⟩
        · rw [hcv v hv]; exact (f ⟨v, hv⟩).1.isLt
        have hmem : ∀ j : Fin k, (f.symm (⟨i, hi⟩, j) : α) ∈ cls W c i := by
          intro j
          refine mem_cls.2 ⟨(f.symm _).2, ?_⟩
          rw [hcv _ (f.symm _).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        have : cls W c i = univ.image fun j : Fin k => (f.symm (⟨i, hi⟩, j) : α) := by
          ext v
          constructor
          · intro hv
            obtain ⟨hvW, hcv'⟩ := mem_cls.1 hv
            refine mem_image.2 ⟨(f ⟨v, hvW⟩).2, mem_univ _, ?_⟩
            have h1 : (f ⟨v, hvW⟩).1 = ⟨i, hi⟩ := Fin.ext (by rw [← hcv v hvW]; exact hcv')
            rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]
          · intro hv
            obtain ⟨j, _, rfl⟩ := mem_image.1 hv
            exact hmem j
        rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
        intro a b hab
        have := f.symm.injective (Subtype.ext hab)
        exact (Prod.ext_iff.1 this).2
      obtain ⟨u, hu, x, hx, hux⟩ := hedge
      obtain ⟨F', hF'⟩ : ∃ F' : SimpleGraph α, F' = F.deleteEdges {s(u, x)} := ⟨_, rfl⟩
      have le : ∀ v, deg F' W v ≤ deg F W v := fun v => by
        refine card_le_card fun w hw => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hw
        rw [hF', SimpleGraph.deleteEdges_adj] at h2
        exact mem_filter.2 ⟨h1, h2.1⟩
      have lt : ∑ v ∈ W, deg F' W v < e := by
        rw [← h]
        refine sum_lt_sum (fun v _ => le v) ⟨u, hu, card_lt_card ?_⟩
        refine ⟨fun w hw => ?_, fun hsub => ?_⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 hw
          rw [hF', SimpleGraph.deleteEdges_adj] at h2
          exact mem_filter.2 ⟨h1, h2.1⟩
        · have := (mem_filter.1 (hsub (mem_filter.2 ⟨hx, hux⟩))).2
          rw [hF', SimpleGraph.deleteEdges_adj] at this
          exact this.2 rfl
      obtain ⟨c, hcm, hcp, hck⟩ := ih _ lt F'
        (fun v hv => by have := le v; have := hdeg v hv; omega) rfl
      have adj' : ∀ a b, F.Adj a b → ¬ (s(a, b) = s(u, x)) → F'.Adj a b := fun a b h1 h2 => by
        rw [hF', SimpleGraph.deleteEdges_adj]; exact ⟨h1, h2⟩
      by_cases hcol : c u = c x
      swap
      · refine ⟨c, hcm, fun a ha b hb hab heq => ?_, hck⟩
        by_cases hs : s(a, b) = s(u, x)
        · rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at heq; exact hcol heq
          · rw [h1, h2] at heq; exact hcol heq.symm
        · exact hcp a ha b hb (adj' a b hab hs) heq
      set i0 := c u with hi0
      have hi0m : i0 < m := hcm u hu
      set S := (cls W c i0).erase x with hS
      have hxcls : x ∈ cls W c i0 := mem_cls.2 ⟨hx, hcol.symm⟩
      have hSk : S.card + 1 = k := by rw [hS, card_erase_add_one hxcls, hck i0 hi0m]
      have hins : insert x S = cls W c i0 := insert_erase hxcls
      have hrest : ∃ d, Equit F (W \ insert x S) (m - 1) k d := by
        rw [hins]
        set d : α → ℕ := fun v => if c v < i0 then c v else c v - 1 with hd
        have memR : ∀ v, v ∈ W \ cls W c i0 ↔ v ∈ W ∧ c v ≠ i0 := fun v => by
          rw [mem_sdiff, mem_cls]
          exact ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩, fun h => ⟨h.1, fun e => h.2 e.2⟩⟩
        refine ⟨d, fun v hv => ?_, fun a ha b hb hab heq => ?_, fun i hi => ?_⟩
        · obtain ⟨h1, h2⟩ := (memR v).1 hv
          have := hcm v h1
          simp only [hd]
          split <;> omega
        · obtain ⟨haW, ha0⟩ := (memR a).1 ha
          obtain ⟨hbW, hb0⟩ := (memR b).1 hb
          have hne : c a ≠ c b := by
            refine hcp a haW b hbW (adj' a b hab fun hs => ?_)
            rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ha0 (by rw [h1])
            · exact ha0 (by rw [h1, ← hcol])
          simp only [hd] at heq
          split at heq <;> split at heq <;> omega
        · have : cls (W \ cls W c i0) d i = cls W c (if i < i0 then i else i + 1) := by
            ext v
            rw [mem_cls, mem_cls, memR]
            simp only [hd]
            constructor
            · rintro ⟨⟨h1, h2⟩, h3⟩
              refine ⟨h1, ?_⟩
              split at h3 <;> split <;> omega
            · rintro ⟨h1, h2⟩
              split at h2
              · exact ⟨⟨h1, by omega⟩, by rw [if_pos (by omega)]; exact h2⟩
              · exact ⟨⟨h1, by omega⟩, by rw [if_neg (by omega)]; omega⟩
          rw [this]
          exact hck _ (by split <;> omega)
      refine core m IH F W k S x hW
        (fun v hv => (mem_cls.1 (mem_of_mem_erase hv)).1) hSk ?_ hx
        (fun h => (mem_erase.1 h).1 rfl) hrest (fun v hv _ => hdeg v hv) ?_
      · intro a ha b hb hab
        obtain ⟨hax, ha'⟩ := mem_erase.1 ha
        obtain ⟨hbx, hb'⟩ := mem_erase.1 hb
        obtain ⟨haW, hca⟩ := mem_cls.1 ha'
        obtain ⟨hbW, hcb⟩ := mem_cls.1 hb'
        refine hcp a haW b hbW (adj' a b hab fun hs => ?_) (hca.trans hcb.symm)
        rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hbx h2
        · exact hax h1
      · have h1 : ∑ s ∈ S, deg F W s ≤ S.card * (m - 1) := by
          rw [← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun s hs => ?_
          have := hdeg s (mem_cls.1 (mem_of_mem_erase hs)).1
          omega
        exact h1.trans (Nat.mul_le_mul_right _ (by omega))

end CliqueFactors

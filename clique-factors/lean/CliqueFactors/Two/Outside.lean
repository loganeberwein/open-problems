import CliqueFactors.Two.Inside

/-!
# Two deficient vertices, part 8: the remaining positions of the second high vertex, and Theorem F
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W S : Finset α} {c : α → ℕ} {m k r p : ℕ}

theorem insert_free' {Y : Finset α} {q : ℕ} {d : α → ℕ} {z : α} (hd : Equit F Y q k d) (hz : z ∉ Y)
    (hfree : ∃ n < q, ∀ w ∈ Y, d w = n → ¬ F.Adj z w) :
    ∃ d' n0, Over F (insert z Y) q k n0 d' := by
  obtain ⟨n, hn, hnz⟩ := hfree
  have dz : Function.update d z n z = n := Function.update_self _ _ _
  have dn : ∀ v ∈ Y, Function.update d z n v = d v := fun v hv =>
    Function.update_of_ne (fun e : v = z => hz (e ▸ hv)) _ _
  refine ⟨Function.update d z n, n, ?_, ?_, hn, ?_⟩
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · rw [dz]; exact hn
    · rw [dn v hv]; exact hd.1 v hv
  · intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab.ne
    · rw [ha', dz, dn b hb']; exact fun e => hnz b hb' e.symm (ha' ▸ hab)
    · rw [hb', dz, dn a ha']; exact fun e => hnz a ha' e (hb' ▸ hab.symm)
    · rw [dn a ha', dn b hb']; exact hd.2.1 a ha' b hb' hab
  · intro i hi
    have h1 : cls Y (Function.update d z n) i = cls Y d i := by
      ext v
      rw [mem_cls, mem_cls]
      exact and_congr_right fun hv => by rw [dn v hv]
    unfold cls
    rw [filter_insert, dz]
    by_cases h : i = n
    · rw [if_pos h.symm, if_pos h, card_insert_of_notMem (fun h => hz (mem_filter.1 h).1)]
      exact congrArg (· + 1) ((congrArg card h1).trans (hd.2.2 i hi))
    · rw [if_neg (Ne.symm h), if_neg h, add_zero]
      exact (congrArg card h1).trans (hd.2.2 i hi)

/-- a vertex with at most one neighbour in class `n` can be inserted, or exchanged with it -/
theorem insert_swap_at {Y : Finset α} {q n : ℕ} {d : α → ℕ} {z : α} (hd : Equit F Y q k d)
    (hz : z ∉ Y) (hn : n < q) (hn1 : ((cls Y d n).filter (F.Adj z)).card ≤ 1) :
    (∃ d' n0, Over F (insert z Y) q k n0 d') ∨
      ∃ x ∈ Y, F.Adj z x ∧ d x = n ∧ ∃ d', Equit F (insert z (Y.erase x)) q k d' := by
  rcases ((cls Y d n).filter (F.Adj z)).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · left
    refine insert_free' hd hz ⟨n, hn, fun w hw hdw hadj => ?_⟩
    exact notMem_empty w (he ▸ mem_filter.2 ⟨mem_cls.2 ⟨hw, hdw⟩, hadj⟩)
  right
  obtain ⟨hxc, hzx⟩ := mem_filter.1 hx
  obtain ⟨hxY, hdx⟩ := mem_cls.1 hxc
  have uniq : ∀ v ∈ Y, d v = n → F.Adj z v → v = x := fun v hv hdv hadj =>
    card_le_one.1 hn1 v (mem_filter.2 ⟨mem_cls.2 ⟨hv, hdv⟩, hadj⟩) x hx
  have dz : Function.update d z n z = n := Function.update_self _ _ _
  have dn : ∀ v ∈ Y.erase x, Function.update d z n v = d v := fun v hv =>
    Function.update_of_ne (fun e : v = z => hz (e ▸ mem_of_mem_erase hv)) _ _
  have zn : z ∉ Y.erase x := fun h => hz (mem_of_mem_erase h)
  refine ⟨x, hxY, hzx, hdx, Function.update d z n, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · rw [dz]; exact hn
    · rw [dn v hv]; exact hd.1 v (mem_of_mem_erase hv)
  · intro a ha b hb hab
    have zz : ∀ b ∈ Y.erase x, F.Adj z b → d b ≠ n := fun b hb hadj e =>
      (mem_erase.1 hb).1 (uniq b (mem_of_mem_erase hb) e hadj)
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab.ne
    · rw [ha', dz, dn b hb']; exact fun e => zz b hb' (ha' ▸ hab) e.symm
    · rw [hb', dz, dn a ha']; exact fun e => zz a ha' (hb' ▸ hab.symm) e
    · rw [dn a ha', dn b hb']
      exact hd.2.1 a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
  · intro i hi
    by_cases h : i = n
    · have : cls (insert z (Y.erase x)) (Function.update d z n) i
          = insert z ((cls Y d n).erase x) := by
        ext v
        rw [mem_cls, mem_insert, mem_insert, mem_erase, mem_erase, mem_cls]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl h1
          · rw [dn v (mem_erase.2 h1), h] at h2
            exact Or.inr ⟨h1.1, h1.2, h2⟩
        · rintro (h1 | h1)
          · exact ⟨Or.inl h1, by rw [h1, dz, h]⟩
          · exact ⟨Or.inr ⟨h1.1, h1.2.1⟩, by rw [dn v (mem_erase.2 ⟨h1.1, h1.2.1⟩), h1.2.2, h]⟩
      rw [this, card_insert_of_notMem (fun h => hz (mem_cls.1 (mem_of_mem_erase h)).1),
        card_erase_add_one hxc]
      exact hd.2.2 n hn
    · rw [← hd.2.2 i hi]
      congr 1
      ext v
      rw [mem_cls, mem_cls, mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · rw [h1, dz] at h2; exact absurd h2.symm h
        · exact ⟨mem_of_mem_erase h1, by rw [← dn v h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        have hvx : v ≠ x := fun e => h (by rw [← h2, e, hdx])
        have := mem_erase.2 ⟨hvx, h1⟩
        exact ⟨Or.inr this, (dn v this).trans h2⟩

/-- a vertex with fewer than `2q` neighbours can be inserted, or exchanged with one neighbour -/
theorem insert_swap {Y : Finset α} {q : ℕ} {d : α → ℕ} {z : α} (hd : Equit F Y q k d) (hz : z ∉ Y)
    (hdeg : deg F Y z < 2 * q) :
    (∃ d' n0, Over F (insert z Y) q k n0 d') ∨
      ∃ x ∈ Y, F.Adj z x ∧ ∃ d', Equit F (insert z (Y.erase x)) q k d' := by
  obtain ⟨n, hn, hn1⟩ : ∃ n < q, ((cls Y d n).filter (F.Adj z)).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    rw [deg_eq_sum hd.1 z] at hdeg
    have : ∑ _n ∈ range q, 2 ≤ ∑ n ∈ range q, ((cls Y d n).filter (F.Adj z)).card :=
      sum_le_sum fun n hn => hcon n (mem_range.1 hn)
    rw [sum_const, card_range, smul_eq_mul] at this
    omega
  exact (insert_swap_at hd hz hn hn1).imp id fun ⟨x, h1, h2, _, h3⟩ => ⟨x, h1, h2, h3⟩

/-- with one neighbour less, the exchanged vertex can be chosen different from `b` -/
theorem insert_swap_avoid {Y : Finset α} {q : ℕ} {d : α → ℕ} {z : α} (b : α)
    (hd : Equit F Y q k d) (hz : z ∉ Y) (hdeg : deg F Y z + 2 ≤ 2 * q) :
    (∃ d' n0, Over F (insert z Y) q k n0 d') ∨
      ∃ x ∈ Y, x ≠ b ∧ F.Adj z x ∧ ∃ d', Equit F (insert z (Y.erase x)) q k d' := by
  by_cases h0 : ∃ n < q, ((cls Y d n).filter (F.Adj z)).card = 0
  · obtain ⟨n, hn, hn0⟩ := h0
    left
    refine insert_free' hd hz ⟨n, hn, fun w hw hdw hadj => ?_⟩
    rw [card_eq_zero] at hn0
    exact notMem_empty w (hn0 ▸ mem_filter.2 ⟨mem_cls.2 ⟨hw, hdw⟩, hadj⟩)
  push Not at h0
  obtain ⟨n, hn, hnb, hn1⟩ :
      ∃ n < q, n ≠ d b ∧ ((cls Y d n).filter (F.Adj z)).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    rw [deg_eq_sum hd.1 z] at hdeg
    have : ∑ n ∈ range q, (2 - if n = d b then 1 else 0) ≤
        ∑ n ∈ range q, ((cls Y d n).filter (F.Adj z)).card :=
      sum_le_sum fun n hn => by
        have h1 := h0 n (mem_range.1 hn)
        by_cases e : n = d b
        · rw [if_pos e]; omega
        · have := hcon n (mem_range.1 hn) e; omega
    have h3 : ∑ n ∈ range q, 2 ≤ ∑ n ∈ range q, (2 - if n = d b then 1 else 0)
        + ∑ n ∈ range q, (if n = d b then 1 else 0) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun n _ => by split <;> omega
    have h4 : ∑ n ∈ range q, (if n = d b then 1 else 0) ≤ 1 := by
      rw [sum_ite_eq']; split <;> omega
    rw [sum_const, card_range, smul_eq_mul] at h3
    omega
  exact (insert_swap_at hd hz hn hn1).imp id fun ⟨x, h1, h2, h4, h3⟩ =>
    ⟨x, h1, fun e => hnb (by rw [← h4, e]), h2, h3⟩

/-- **Two accessible classes.** If only the root and the class of `w` are accessible, `w` can be
thrown out and three classes become accessible. -/
theorem two_classes {w : α} (hw : w ∈ W) (hwS : w ∉ S) (hno : ¬ ∃ c, Equit F W m k c)
    (hn : ∀ v ∈ W, v ∉ S → v ≠ w → deg F W v + 1 ≤ m) (hwd : deg F W w + 3 ≤ 2 * m)
    (hst : Stt F W m k r S c) (hwA : c w ∈ Acc F W c m r) (h2 : (Acc F W c m r).card = 2) :
    ∃ c', Stt F W m k r S c' ∧ 3 ≤ (Acc F W c' m r).card := by
  obtain ⟨p, hpr, h, hS⟩ := id hst
  obtain ⟨q, hq1, hq, hBk⟩ := h.card_bk hno
  have hcon := acc_conn (F := F) h.rm h.lt
  set A := Acc F W c m r with hA
  set B := Bk W c A with hB
  have hwr : c w ≠ r := fun e => hwS (hS ▸ mem_cls.2 ⟨hw, e⟩)
  have wmem : w ∈ cls W c (c w) := mem_cls.2 ⟨hw, rfl⟩
  have hrA : r ∈ A := h.root_mem
  have hAe : A.erase (c w) = {r} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_erase.2 ⟨hwr.symm, hrA⟩)) ?_).symm
    rw [card_erase_of_mem hwA, card_singleton]; omega
  have hPc : Conn (Arc F W c) r {r} :=
    ⟨mem_singleton_self _, fun x hx => by rw [mem_singleton.1 hx]⟩
  have hPA : ({r} : Finset ℕ) ⊆ A := singleton_subset_iff.2 hrA
  have hwP : c w ∉ ({r} : Finset ℕ) := fun h => hwr (mem_singleton.1 h)
  have nrm : ∀ v ∈ W, c v ≠ r → v ≠ w → deg F W v + 1 ≤ m := fun v hv hvr hvw =>
    hn v hv (fun hvS => hvr (mem_cls.1 (hS.symm ▸ hvS : v ∈ cls W c r)).2) hvw
  have hBn : ∀ y ∈ B, deg F W y + 1 ≤ m := fun y hy =>
    nrm y (mem_bk.1 hy).1 (fun e => (mem_bk.1 hy).2 (e ▸ hrA))
      fun e => (mem_bk.1 hy).2 (e ▸ hwA)
  have hBdeg : ∀ y ∈ B, deg F B y + 1 ≤ q := fun y hy => by
    have h1 := h.lower (Subset.refl _) fun j hj => h.nb_bk hy hj
    have h2 := hBn y hy
    rw [← hA, ← hB] at h1
    omega
  have dagger : ∀ y ∈ B, ∃ d, Equit F (B.erase y) q k d := fun y hy => by
    refine hs_all α q F (B.erase y) k ?_ fun v hv => ?_
    · rw [card_erase_of_mem hy, hBk, Nat.add_sub_cancel, mul_comm]
    · have h1 : deg F (B.erase y) v ≤ deg F B v :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have := hBdeg v (mem_of_mem_erase hv)
      omega
  set V := cls W c (c w) with hV
  have hVk : V.card = k := h.card_acc' hno hwA hwr
  obtain ⟨v0, hv0, hv0n⟩ : ∃ v0 ∈ V, ∀ x ∈ cls W c r, ¬ F.Adj v0 x := by
    obtain ⟨X, hX, hXa⟩ := exists_out hcon hwA hwr
    have hXr : X ∈ A.erase (c w) := mem_erase.2 (mem_rem.1 hX).1
    rw [hAe, mem_singleton] at hXr
    rw [hXr] at hXa
    exact (arc_iff.1 hXa).2
  have solo_r : ∀ z ∈ V, ∀ y ∈ B, SoloIn F V z y → ∃ x ∈ cls W c r, F.Adj z x := fun z hz y hy hs =>
    h.solo_nb hno hPc hPA hwP hq hy (dagger y hy) hwA hz hs.2 (mem_singleton_self r)
  have low1 : ∀ z, (∃ x ∈ cls W c r, F.Adj z x) → 1 + deg F B z ≤ deg F W z := fun z hz => by
    have := h.lower hPA (y := z) (fun j hj => by rw [mem_singleton.1 hj]; exact hz)
    rwa [card_singleton] at this
  have low0 : ∀ z, deg F B z ≤ deg F W z := fun z =>
    card_le_card (filter_subset_filter _ h.bk_subset)
  have hVn : ∀ z ∈ V, z ≠ w → deg F W z + 1 ≤ m := fun z hz hzw =>
    nrm z (mem_cls.1 hz).1 (by rw [(mem_cls.1 hz).2]; exact hwr) hzw
  by_cases hex : ∃ y1 ∈ B, ∃ y2 ∈ B, SoloIn F V w y1 ∧ SoloIn F V w y2 ∧ y1 ≠ y2 ∧ ¬ F.Adj y1 y2
  swap
  · -- counting
    exfalso
    obtain ⟨Nv, hNv⟩ : ∃ Nv : α → Prop, ∀ y, ¬ Nv y := ⟨fun _ => False, fun _ h => h⟩
    set sl : α → Finset α := fun z => B.filter fun y => SoloIn F V z y ∧ ¬ Nv y with hsl
    have msl : ∀ z y, y ∈ sl z ↔ y ∈ B ∧ SoloIn F V z y := fun z y => by
      rw [hsl, mem_filter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hNv y⟩⟩
    have hcount := half_count (F := F) (B := B) (V := V) Nv (fun y hy => h.nb_bk hy hwA)
    have e0 : (B.filter Nv).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun y _ => hNv y
    rw [e0, add_zero, hBk] at hcount
    change 2 * (q * k + 1) ≤ ∑ z ∈ V, (deg F B z + (sl z).card) at hcount
    have sldeg : ∀ z, (sl z).card ≤ deg F B z := fun z => card_le_card fun y hy => by
      obtain ⟨h1, h2⟩ := (msl z y).1 hy
      exact mem_filter.2 ⟨h1, h2.1.symm⟩
    have norm : ∀ z ∈ V, z ≠ w → deg F B z + (sl z).card ≤ 2 * q := by
      intro z hz hzw
      have a1 := hVn z hz hzw
      rcases (sl z).eq_empty_or_nonempty with he | ⟨y, hy⟩
      · have := low0 z; rw [he, card_empty]; omega
      · obtain ⟨hyB, hys⟩ := (msl z y).1 hy
        have := low1 z (solo_r z hz y hyB hys)
        have := sldeg z
        omega
    have v0s : (sl v0).card = 0 := by
      rw [card_eq_zero]
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨h1, h2⟩ := (msl v0 y).1 hy
      obtain ⟨x, hx, hadj⟩ := solo_r v0 hv0 y h1 h2
      exact hv0n x hx hadj
    have eqk : ∀ k', (k' + 1) * (2 * q) = 2 * (q * (k' + 1)) := fun k' => by ring
    by_cases hvw : v0 = w
    · have hrest : ∑ z ∈ V.erase w, (deg F B z + (sl z).card) ≤ (k - 1) * (2 * q) := by
        refine (sum_le_sum fun z hz => norm z (mem_of_mem_erase hz) (mem_erase.1 hz).1).trans ?_
        rw [sum_const, smul_eq_mul, card_erase_of_mem wmem, hVk]
      rw [← add_sum_erase _ _ wmem] at hcount
      rw [hvw] at v0s
      have := low0 w
      have hk1 : 1 ≤ k := by have := card_pos.2 ⟨w, wmem⟩; omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e1 : 2 * (q * (k' + 1) + 1) = 2 * (k' * q) + 2 * q + 2 := by ring
      have e2 : k' * (2 * q) = 2 * (k' * q) := by ring
      rw [Nat.add_sub_cancel] at hrest
      omega
    · have hwval : deg F B w + (sl w).card ≤ 3 * q := by
        rcases (sl w).eq_empty_or_nonempty with he | ⟨y, hy⟩
        · have := low0 w; rw [he, card_empty]; omega
        · obtain ⟨hyB, hys⟩ := (msl w y).1 hy
          have a1 := low1 w (solo_r w wmem y hyB hys)
          have a2 : (sl w).card ≤ q := by
            have hsub : (sl w).erase y ⊆ B.filter (F.Adj y) := fun y' hy' => by
              obtain ⟨b1, b2⟩ := mem_erase.1 hy'
              obtain ⟨b3, b4⟩ := (msl w y').1 b2
              refine mem_filter.2 ⟨b3, ?_⟩
              by_contra hna
              exact hex ⟨y, hyB, y', b3, hys, b4, b1.symm, hna⟩
            have b5 := card_le_card hsub
            rw [card_erase_of_mem hy] at b5
            have := hBdeg y hyB
            change _ ≤ deg F B y at b5
            omega
          omega
      have hv0e : v0 ∈ V.erase w := mem_erase.2 ⟨hvw, hv0⟩
      have hrest : ∑ z ∈ (V.erase w).erase v0, (deg F B z + (sl z).card) ≤ (k - 2) * (2 * q) := by
        refine (sum_le_sum fun z hz => norm z (mem_of_mem_erase (mem_of_mem_erase hz))
          (mem_erase.1 (mem_of_mem_erase hz)).1).trans ?_
        rw [sum_const, smul_eq_mul, card_erase_of_mem hv0e, card_erase_of_mem wmem, hVk]
        exact le_of_eq (by rw [Nat.sub_sub])
      rw [← add_sum_erase _ _ wmem, ← add_sum_erase _ _ hv0e] at hcount
      have hk2 : 2 ≤ k := by
        have := card_pos.2 ⟨v0, hv0e⟩
        rw [card_erase_of_mem wmem, hVk] at this
        omega
      have := low0 v0
      have := hVn v0 hv0 hvw
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [Nat.add_sub_cancel] at hrest
      have e1 : 2 * (q * (k' + 2) + 1) = 2 * (k' * q) + 4 * q + 2 := by ring
      have e2 : k' * (2 * q) = 2 * (k' * q) := by ring
      omega
  -- throw `w` out
  obtain ⟨y1, hy1, y2, hy2, hs1, hs2, h12, hnadj⟩ := hex
  have hwnr := solo_r w wmem y1 hy1 hs1
  have hv0w : v0 ≠ w := fun e => by
    obtain ⟨x, hx, hadj⟩ := hwnr
    exact hv0n x hx (e ▸ hadj)
  have hwB : w ∉ B := h.not_bk hwA wmem
  have hy1V : y1 ∉ V := fun h' => h.not_bk hwA h' hy1
  have I0ind : ∀ a ∈ insert y1 (V.erase w), ∀ b ∈ insert y1 (V.erase w), ¬ F.Adj a b := by
    have yy : ∀ b ∈ V.erase w, ¬ F.Adj y1 b := fun b hb hadj =>
      (mem_erase.1 hb).1 (hs1.2 b (mem_erase.1 hb).2 hadj)
    intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact hab.ne (ha'.trans hb'.symm)
    · exact yy b hb' (ha' ▸ hab)
    · exact yy a ha' (hb' ▸ hab.symm)
    · exact h.indep a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
  have hv0I : v0 ∈ insert y1 (V.erase w) := mem_insert_of_mem (mem_erase.2 ⟨hv0w, hv0⟩)
  have I0k : (insert y1 (V.erase w)).card = k := by
    rw [card_insert_of_notMem (fun h => hy1V (mem_of_mem_erase h)), card_erase_add_one wmem, hVk]
  have key : ∃ d' n0, Over F (insert w (B.erase y1)) q k n0 d' := by
    obtain ⟨d, hd⟩ := dagger y1 hy1
    have hdw : deg F (B.erase y1) w < 2 * q := by
      have hlt : deg F (B.erase y1) w < deg F B w := by
        refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ (erase_subset _ _))).2
          ⟨y1, mem_filter.2 ⟨hy1, hs1.1.symm⟩, fun h => ?_⟩)
        exact (mem_erase.1 (mem_filter.1 h).1).1 rfl
      have := low1 w hwnr
      omega
    rcases insert_swap hd (fun h => hwB (mem_of_mem_erase h)) hdw with hov | ⟨x, hx, hwx, d', hd'⟩
    · exact hov
    obtain ⟨hxy, hxB⟩ := mem_erase.1 hx
    have hxV : x ∉ V := fun h' => h.not_bk hwA h' hxB
    have hxw : x ≠ w := fun e => hwB (e ▸ hxB)
    by_cases hnb : ∃ t ∈ insert y1 (V.erase w), F.Adj x t
    · obtain ⟨t, ht, hxt⟩ := hnb
      obtain ⟨t', ht', hxt'⟩ := h.nb_bk hxB hrA
      have htY : t ∉ insert w ((B.erase y1).erase x) := by
        intro hc
        rcases mem_insert.1 hc with e | e
        · rcases mem_insert.1 ht with e' | e'
          · exact hwB (e ▸ e' ▸ hy1)
          · exact (mem_erase.1 e').1 e
        · have e1 := mem_of_mem_erase e
          rcases mem_insert.1 ht with e' | e'
          · exact (mem_erase.1 e1).1 e'
          · exact h.not_bk hwA (mem_of_mem_erase e') (mem_of_mem_erase e1)
      have ht'Y : t' ∉ insert w ((B.erase y1).erase x) := by
        intro hc
        rcases mem_insert.1 hc with e | e
        · exact hwr (by rw [← e]; exact (mem_cls.1 ht').2)
        · exact h.not_bk hrA ht' (mem_of_mem_erase (mem_of_mem_erase e))
      have htt : t ≠ t' := by
        intro e
        rw [← e] at ht'
        rcases mem_insert.1 ht with e' | e'
        · exact h.not_bk hrA (e' ▸ ht') hy1
        · exact hwr ((mem_cls.1 (mem_of_mem_erase e')).2.symm.trans (mem_cls.1 ht').2)
      have htW : t ∈ W := by
        rcases mem_insert.1 ht with e' | e'
        · rw [e']; exact (mem_bk.1 hy1).1
        · exact (mem_cls.1 (mem_of_mem_erase e')).1
      have hdx : deg F (insert w ((B.erase y1).erase x)) x < q := by
        have hsub : insert t (insert t' ((insert w ((B.erase y1).erase x)).filter (F.Adj x)))
            ⊆ W.filter (F.Adj x) := by
          refine insert_subset (mem_filter.2 ⟨htW, hxt⟩) (insert_subset
            (mem_filter.2 ⟨(mem_cls.1 ht').1, hxt'⟩) (filter_subset_filter _ ?_))
          exact insert_subset hw ((erase_subset _ _).trans ((erase_subset _ _).trans h.bk_subset))
        have h3 := card_le_card hsub
        rw [card_insert_of_notMem, card_insert_of_notMem (fun h => ht'Y (mem_filter.1 h).1)] at h3
        · have := hBn x hxB
          change deg F (insert w ((B.erase y1).erase x)) x + 1 + 1 ≤ deg F W x at h3
          omega
        · rw [mem_insert, not_or]
          exact ⟨htt, fun h => htY (mem_filter.1 h).1⟩
      have e : insert x (insert w ((B.erase y1).erase x)) = insert w (B.erase y1) := by
        rw [insert_comm, insert_erase hx]
      rw [← e]
      refine insert_free hd' (fun hc => ?_) hdx
      rcases mem_insert.1 hc with e | e
      · exact hxw e
      · exact notMem_erase _ _ e
    · push Not at hnb
      exfalso
      refine h.replace_finish hno (I0 := insert x (insert y1 (V.erase w)))
        (Y := insert w ((B.erase y1).erase x)) hq hwA hwr (fun v => ?_) (fun v hv hv' => ?_) ?_
        ?_ hd' hPc hPA hwP (mem_singleton_self r) (mem_insert_of_mem hv0I) hv0n
      · simp only [mem_insert, mem_erase]
        constructor
        · rintro ((h | h | h) | (h | h))
          · exact Or.inr (h ▸ hxB)
          · exact Or.inr (h ▸ hy1)
          · exact Or.inl h.2
          · exact Or.inl (by rw [h]; exact wmem)
          · exact Or.inr h.2.2
        · rintro (h | h)
          · by_cases e : v = w
            · exact Or.inr (Or.inl e)
            · exact Or.inl (Or.inr (Or.inr ⟨e, h⟩))
          · by_cases e : v = x
            · exact Or.inl (Or.inl e)
            by_cases e' : v = y1
            · exact Or.inl (Or.inr (Or.inl e'))
            · exact Or.inr (Or.inr ⟨e, e', h⟩)
      · have hvB : v = w ∨ (v ∈ B ∧ v ≠ y1 ∧ v ≠ x) := by
          rcases mem_insert.1 hv' with e | e
          · exact Or.inl e
          · obtain ⟨e1, e2⟩ := mem_erase.1 e
            exact Or.inr ⟨mem_of_mem_erase e2, (mem_erase.1 e2).1, e1⟩
        rcases mem_insert.1 hv with e | e
        · rcases hvB with e' | e'
          · exact hxw (e.symm.trans e')
          · exact e'.2.2 e
        rcases mem_insert.1 e with e | e
        · rcases hvB with e' | e'
          · exact hwB (e'.symm.trans e ▸ hy1)
          · exact e'.2.1 e
        · rcases hvB with e' | e'
          · exact (mem_erase.1 e).1 e'
          · exact h.not_bk hwA (mem_of_mem_erase e) e'.1
      · intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact hab.ne (ha'.trans hb'.symm)
        · exact hnb b hb' (ha' ▸ hab)
        · exact hnb a ha' (hb' ▸ hab.symm)
        · exact I0ind a ha' b hb' hab
      · rw [card_insert_of_notMem, I0k]
        rw [mem_insert, not_or]
        exact ⟨hxy, fun h => hxV (mem_of_mem_erase h)⟩
  obtain ⟨d', n0, hd'⟩ := key
  obtain ⟨c', p', g1, g2, g3, g4, g5, _⟩ := h.replace hno (I0 := insert y1 (V.erase w))
    (Y := insert w (B.erase y1)) hq hwA hwr
    (by
      intro v
      rw [mem_insert, mem_insert, mem_erase, mem_erase]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inr (h ▸ hy1)
        · exact Or.inl h.2
        · exact Or.inl (by rw [h]; exact wmem)
        · exact Or.inr h.2
      · rintro (h | h)
        · by_cases hvz : v = w
          · exact Or.inr (Or.inl hvz)
          · exact Or.inl (Or.inr ⟨hvz, h⟩)
        · by_cases hvy : v = y1
          · exact Or.inl (Or.inl hvy)
          · exact Or.inr (Or.inr ⟨hvy, h⟩))
    (by
      intro v hv hv'
      rcases mem_insert.1 hv with h1 | h1 <;> rcases mem_insert.1 hv' with h2 | h2
      · exact hwB ((h1.symm.trans h2) ▸ hy1)
      · exact (mem_erase.1 h2).1 h1
      · exact (mem_erase.1 h1).1 h2
      · exact h.not_bk hwA (mem_of_mem_erase h1) (mem_of_mem_erase h2))
    I0ind I0k hd'
  have := (replace_gain hwA (insert_subset hw ((erase_subset _ _).trans h.bk_subset))
    g2 g3 g4 g5 hPc hPA hwP (mem_singleton_self r) hv0I hv0n
    (mem_insert_of_mem (mem_erase.2 ⟨h12.symm, hy2⟩))
    (by
      intro x hx hadj
      rcases mem_insert.1 hx with h1 | h1
      · exact hnadj (h1 ▸ hadj.symm)
      · exact (mem_erase.1 h1).1 (hs2.2 x (mem_erase.1 h1).2 hadj))).2
  exact ⟨c', ⟨p', fun e => g1 (by rw [e]; exact hrA), g2, (g4 r hrA hwr.symm).trans hS⟩, by
    rw [card_singleton] at this; exact this⟩

/-- **Push.** If `w` lies outside the accessible part and has exactly one neighbour in the accessible
class `i`, move it there. -/
theorem push_in {w : α} (hwW : w ∈ W) (hwS : w ∉ S) (hno : ¬ ∃ c, Equit F W m k c)
    (hn : ∀ v ∈ W, v ∉ S → v ≠ w → deg F W v + 1 ≤ m)
    (hst : Stt F W m k r S c) (hw : w ∈ Bk W c (Acc F W c m r))
    {i : ℕ} (hi : i ∈ Acc F W c m r) (hir : i ≠ r) {z : α} (hz : z ∈ cls W c i)
    (hs : SoloIn F (cls W c i) z w)
    (h2 : 2 ≤ (Rem (Arc F W c) r (Acc F W c m r) i).card) : False := by
  obtain ⟨p, hpr, h, hS⟩ := id hst
  obtain ⟨q, hq1, hq, hBk⟩ := h.card_bk hno
  have hcon := acc_conn (F := F) h.rm h.lt
  set A := Acc F W c m r with hA
  set B := Bk W c A with hB
  set Q := Rem (Arc F W c) r A i with hQ
  have hrA : r ∈ A := h.root_mem
  have hQc : Conn (Arc F W c) r Q := rem_conn hrA hir
  have hQA : Q ⊆ A := rem_subset
  have hiQ : i ∉ Q := fun h => (mem_rem.1 h).1.1 rfl
  have hBdeg : ∀ y ∈ B, y ≠ w → deg F B y + 1 ≤ q := fun y hy hyw => by
    have h1 := h.lower (Subset.refl _) fun j hj => h.nb_bk hy hj
    have h2 := hn y (mem_bk.1 hy).1 (fun hyS =>
      (mem_bk.1 hy).2 ((mem_cls.1 (hS.symm ▸ hyS : y ∈ cls W c r)).2 ▸ hrA)) hyw
    rw [← hA, ← hB] at h1
    omega
  obtain ⟨d, hd⟩ : ∃ d, Equit F (B.erase w) q k d := by
    refine hs_all α q F (B.erase w) k ?_ fun v hv => ?_
    · rw [card_erase_of_mem hw, hBk, Nat.add_sub_cancel, mul_comm]
    · have h1 : deg F (B.erase w) v ≤ deg F B v :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have := hBdeg v (mem_of_mem_erase hv) (mem_erase.1 hv).1
      omega
  have hzQ : ∀ X ∈ Q, ∃ x ∈ cls W c X, F.Adj z x := fun X hX =>
    h.solo_nb hno hQc hQA hiQ hq hw ⟨d, hd⟩ hi hz hs.2 hX
  obtain ⟨X0, hX0, hiX0⟩ := exists_out hcon hi hir
  obtain ⟨_, v, hv, hvn⟩ := arc_iff.1 hiX0
  have hvz : v ≠ z := fun e => by
    obtain ⟨x, hx, hadj⟩ := hzQ X0 hX0
    exact hvn x hx (e ▸ hadj)
  have hzW := (mem_cls.1 hz).1
  have hzB : z ∉ B := h.not_bk hi hz
  have hzw : z ≠ w := fun e => hzB (e ▸ hw)
  -- the final step for both ways of placing `z`
  have fin : ∀ c' p', p' ≠ r → Big F W m k r p' c' →
      cls W c' i = insert w ((cls W c i).erase z) → (∀ j ∈ Q, cls W c' j = cls W c j) → False := by
    intro c' p' g1 g2 g3 g4
    have k1 := conn_insert (hQc.congr_cls g4) hX0 (i := i)
      (arc_iff.2 ⟨fun e => hiQ (e ▸ hX0), v, by
        rw [g3]; exact mem_insert_of_mem (mem_erase.2 ⟨hvz, hv⟩), by rw [g4 X0 hX0]; exact hvn⟩)
    have sub : insert i Q ⊆ Acc F W c' m r := conn_subset_acc
      (insert_subset (acc_subset hi) (hQA.trans acc_subset)) k1
    have hcw : c' w = i := (mem_cls.1 (g3 ▸ mem_insert_self w _ : w ∈ cls W c' i)).2
    refine hno (inside hwW hwS hn ⟨c', ⟨p', g1, g2, (g4 r hQc.1).trans hS⟩, ?_, ?_⟩)
    · rw [hcw]; exact sub (mem_insert_self _ _)
    · have := card_le_card sub
      rw [card_insert_of_notMem hiQ] at this
      omega
  by_cases hall : ∀ X ∈ A.erase i, ∃ x ∈ cls W c X, F.Adj z x
  · have hzq : deg F B z ≤ q := h.deg_le_of_all hq hi (hn z hzW (fun hzS =>
      hir ((mem_cls.1 hz).2.symm.trans (mem_cls.1 (hS.symm ▸ hzS : z ∈ cls W c r)).2)) hzw) hall
    obtain ⟨d', n0, hd'⟩ := insert_free (F := F) (z := z) hd (fun h => hzB (mem_of_mem_erase h)) (by
      refine lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset
        (filter_subset_filter _ (erase_subset _ _))).2
          ⟨w, mem_filter.2 ⟨hw, hs.1.symm⟩, fun h => ?_⟩)) hzq
      exact (mem_erase.1 (mem_filter.1 h).1).1 rfl)
    have hwi : w ∉ cls W c i := fun h' => h.not_bk hi h' hw
    obtain ⟨c', p', g1, g2, g3, g4, _⟩ := h.replace hno (I0 := insert w ((cls W c i).erase z))
      (Y := insert z (B.erase w)) hq hi hir
      (by
        intro v
        rw [mem_insert, mem_insert, mem_erase, mem_erase]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inr (h ▸ hw)
          · exact Or.inl h.2
          · exact Or.inl (h ▸ hz)
          · exact Or.inr h.2
        · rintro (h | h)
          · by_cases hvz : v = z
            · exact Or.inr (Or.inl hvz)
            · exact Or.inl (Or.inr ⟨hvz, h⟩)
          · by_cases hvy : v = w
            · exact Or.inl (Or.inl hvy)
            · exact Or.inr (Or.inr ⟨hvy, h⟩))
      (by
        intro v hv hv'
        rcases mem_insert.1 hv with h1 | h1 <;> rcases mem_insert.1 hv' with h2 | h2
        · exact hzw (h2.symm.trans h1)
        · exact (mem_erase.1 h2).1 h1
        · exact (mem_erase.1 h1).1 h2
        · exact h.not_bk hi (mem_of_mem_erase h1) (mem_of_mem_erase h2))
      (by
        have yy : ∀ b ∈ (cls W c i).erase z, ¬ F.Adj w b := fun b hb hadj =>
          (mem_erase.1 hb).1 (hs.2 b (mem_erase.1 hb).2 hadj)
        intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact hab.ne (ha'.trans hb'.symm)
        · exact yy b hb' (ha' ▸ hab)
        · exact yy a ha' (hb' ▸ hab.symm)
        · exact h.indep a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab)
      (by rw [card_insert_of_notMem (fun h => hwi (mem_of_mem_erase h)), card_erase_add_one hz,
        h.card_acc' hno hi hir]) hd'
    exact fin c' p' (fun e => g1 (by rw [e]; exact hrA)) g2 g3 fun j hj =>
      g4 j (hQA hj) (fun e => hiQ (e ▸ hj))
  · push Not at hall
    obtain ⟨X, hX, hXn⟩ := hall
    obtain ⟨hXi, hXA⟩ := mem_erase.1 hX
    have hXQ : X ∉ Q := fun h => by
      obtain ⟨x, hx, hadj⟩ := hzQ X h
      exact hXn x hx hadj
    obtain ⟨c', g1, g2, _, g4⟩ := h.swapA hno hq hw hd hi hz hs.2 hXA hXi hXn
    exact fin c' X (fun e => hXQ (e ▸ hQc.1)) g1 g2 fun j hj =>
      g4 j (hQA hj) (fun e => hiQ (e ▸ hj)) (fun e => hXQ (e ▸ hj))

/-- **Main step.** The root contains every high vertex except `w`, `deg w ≤ 2m - 3`, and some vertex
has no neighbour in the root. -/
theorem main2 {w : α} (hwW : w ∈ W) (hwS : w ∉ S)
    (hn : ∀ v ∈ W, v ∉ S → v ≠ w → deg F W v + 1 ≤ m) (hwd : deg F W w + 3 ≤ 2 * m)
    (hst : ∃ c, Stt F W m k r S c)
    (hy0 : ∃ y ∈ W, y ∉ S ∧ ∀ s ∈ S, ¬ F.Adj y s) : ∃ c, Equit F W m k c := by
  by_contra hno
  obtain ⟨c, hst, hmax⟩ := exists_max (Q := Stt F W m k r S)
    (fun c => (Acc F W c m r).card) m acc_card_le hst
  obtain ⟨p, hpr, h, hS⟩ := id hst
  obtain ⟨y0, hy0W, hy0S, hy0n⟩ := hy0
  have h2 : 2 ≤ (Acc F W c m r).card := two_le_acc h hy0W (hS ▸ hy0S) (hS ▸ hy0n)
  by_cases hwA : c w ∈ Acc F W c m r
  · by_cases h3 : 3 ≤ (Acc F W c m r).card
    · exact hno (inside hwW hwS hn ⟨c, hst, hwA, h3⟩)
    · obtain ⟨c', g1, g2⟩ := two_classes hwW hwS hno hn hwd hst hwA (by omega)
      have := hmax c' g1
      omega
  obtain ⟨q, hq1, hq, hBk⟩ := h.card_bk hno
  have hcon := acc_conn (F := F) h.rm h.lt
  have hw : w ∈ Bk W c (Acc F W c m r) := mem_bk.2 ⟨hwW, hwA⟩
  have push : ∀ i ∈ Acc F W c m r, i ≠ r → nb F W c w i ≤ 1 →
      (Rem (Arc F W c) r (Acc F W c m r) i).card ≤ 1 := by
    intro i hi hir hnb
    by_contra hlt
    obtain ⟨z, hz, hadj⟩ := h.nb_bk hw hi
    exact push_in hwW hwS hno hn hst hw hi hir hz ⟨hadj, fun x hx hwx =>
      card_le_one.1 hnb x (mem_filter.2 ⟨hx, hwx⟩) z (mem_filter.2 ⟨hz, hadj⟩)⟩ (by omega)
  set A := Acc F W c m r with hA
  set B := Bk W c A with hB
  have hrA : r ∈ A := h.root_mem
  -- at most one class besides the root contains exactly one neighbour of `w`
  have uniq : ∀ i ∈ A, ∀ j ∈ A, i ≠ r → j ≠ r → nb F W c w i ≤ 1 → nb F W c w j ≤ 1 → i = j := by
    intro i hi j hj hir hjr h1 h2
    by_contra hij
    have a1 := push i hi hir h1
    have a2 := push j hj hjr h2
    obtain ⟨X, hX, hiX⟩ := exists_out hcon hi hir
    have hXr : X = r := card_le_one.1 a1 X hX r (rem_conn hrA hir).1
    have a3 := (rem_conn (R := Arc F W c) hrA hjr).1
    have a4 := rem_closed hi hij a3 (hXr ▸ hiX)
    exact hir (card_le_one.1 a2 i a4 r a3)
  have hN : deg F B w + 1 ≤ 2 * q := by
    have e1 := h.split w
    rw [← hA, ← hB] at e1
    have e2 : 2 * A.card ≤ ∑ j ∈ A, nb F W c w j + 2 := by
      by_cases hex : ∃ i ∈ A, i ≠ r ∧ nb F W c w i ≤ 1
      · obtain ⟨i, hi, hir, hi1⟩ := hex
        have hie : i ∈ A.erase r := mem_erase.2 ⟨hir, hi⟩
        rw [← add_sum_erase _ _ hrA, ← add_sum_erase _ _ hie]
        have b1 : 1 ≤ nb F W c w r := nb_pos (h.nb_bk hw hrA)
        have b2 : 1 ≤ nb F W c w i := nb_pos (h.nb_bk hw hi)
        have b3 : ((A.erase r).erase i).card * 2 ≤ ∑ j ∈ (A.erase r).erase i, nb F W c w j := by
          rw [← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hji, hj⟩ := mem_erase.1 hj
          obtain ⟨hjr, hj⟩ := mem_erase.1 hj
          by_contra hlt
          exact hji (uniq j hj i hi hjr hir (by omega) hi1)
        rw [card_erase_of_mem hie, card_erase_of_mem hrA] at b3
        omega
      · push Not at hex
        rw [← add_sum_erase _ _ hrA]
        have b1 : 1 ≤ nb F W c w r := nb_pos (h.nb_bk hw hrA)
        have b3 : (A.erase r).card * 2 ≤ ∑ j ∈ A.erase r, nb F W c w j := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun j hj => hex j (mem_of_mem_erase hj) (mem_erase.1 hj).1
        rw [card_erase_of_mem hrA] at b3
        omega
    omega
  have nrm : ∀ v ∈ W, c v ≠ r → v ≠ w → deg F W v + 1 ≤ m := fun v hv hvr hvw =>
    hn v hv (fun hvS => hvr (mem_cls.1 (hS.symm ▸ hvS : v ∈ cls W c r)).2) hvw
  have hBn : ∀ y ∈ B, y ≠ w → deg F W y + 1 ≤ m := fun y hy =>
    nrm y (mem_bk.1 hy).1 (fun e => (mem_bk.1 hy).2 (e ▸ hrA))
  have hBdeg : ∀ y ∈ B, y ≠ w → deg F B y + 1 ≤ q := fun y hy hyw => by
    have h1 := h.lower (Subset.refl _) fun j hj => h.nb_bk hy hj
    have h2 := hBn y hy hyw
    rw [← hA, ← hB] at h1
    omega
  have mono : ∀ y v, deg F (B.erase y) v ≤ deg F B v := fun y v =>
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  have cardE : ∀ y ∈ B, (B.erase y).card = k * q := fun y hy => by
    rw [card_erase_of_mem hy, hBk, Nat.add_sub_cancel, mul_comm]
  -- colourings of `B - y`
  have dag : ∀ y ∈ B, ¬ (∃ d, Equit F (B.erase y) q k d) →
      y ≠ w ∧ ¬ F.Adj w y ∧ 2 ≤ q ∧ ∀ x ∈ B.erase y, x ≠ w → ¬ F.Adj w x →
        q ≤ deg F (B.erase y) x + 1 ∧ ∀ v ∈ B.erase y, F.Adj x v → ¬ F.Adj w v := by
    intro y hy hfail
    have nE : ∀ v ∈ B.erase y, v ≠ w → deg F (B.erase y) v + 1 ≤ q := fun v hv hvw => by
      have := mono y v
      have := hBdeg v (mem_of_mem_erase hv) hvw
      omega
    have hyw : y ≠ w := by
      intro e
      refine hfail (hs_all α q F (B.erase y) k (cardE y hy) fun v hv => ?_)
      exact nE v hv fun e' => (mem_erase.1 hv).1 (e'.trans e.symm)
    have hbig : 2 * q < deg F (B.erase y) w + 2 := by
      by_contra hlt
      exact hfail (oneHigh q k F (B.erase y) w (cardE y hy) (by omega) nE)
    have hwy : ¬ F.Adj w y := by
      intro hadj
      have : deg F (B.erase y) w < deg F B w := by
        refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ (erase_subset _ _))).2
          ⟨y, mem_filter.2 ⟨hy, hadj⟩, fun h => ?_⟩)
        exact (mem_erase.1 (mem_filter.1 h).1).1 rfl
      omega
    refine ⟨hyw, hwy, ?_, fun x hx hxw hwx => exceptional (cardE y hy)
      (mem_erase.2 ⟨hyw.symm, hw⟩) (by have := mono y w; omega) nE hfail hx hxw hwx⟩
    obtain ⟨x, hx⟩ : (B.filter (F.Adj w)).Nonempty := by
      refine card_pos.1 ?_
      change 0 < deg F B w
      have := mono y w
      omega
    obtain ⟨hxB, hwx⟩ := mem_filter.1 hx
    have := hBdeg x hxB hwx.ne.symm
    have : 0 < deg F B x := card_pos.2 ⟨w, mem_filter.2 ⟨hw, hwx.symm⟩⟩
    omega
  obtain ⟨ys, hys⟩ : ∃ ys, ∀ y ∈ B, (y ≠ ys ∨ q < 2) → ∃ d, Equit F (B.erase y) q k d := by
    by_cases hf : ∃ ys ∈ B, ¬ ∃ d, Equit F (B.erase ys) q k d
    swap
    · push Not at hf
      exact ⟨w, fun y hy _ => hf y hy⟩
    obtain ⟨ys, hysB, hf⟩ := hf
    obtain ⟨a1, a2, a3, a4⟩ := dag ys hysB hf
    refine ⟨ys, fun y hy hor => ?_⟩
    by_contra hf'
    obtain ⟨b1, b2, _, b4⟩ := dag y hy hf'
    have hne : y ≠ ys := hor.resolve_right (by omega)
    have hyE : y ∈ B.erase ys := mem_erase.2 ⟨hne, hy⟩
    obtain ⟨e1, e2⟩ := a4 y hyE b1 b2
    obtain ⟨x, hx⟩ : ((B.erase ys).filter (F.Adj y)).Nonempty := by
      refine card_pos.1 ?_
      change 0 < deg F (B.erase ys) y
      omega
    obtain ⟨hxE, hyx⟩ := mem_filter.1 hx
    have hxB := mem_of_mem_erase hxE
    have hwx := e2 x hxE hyx
    have hxw : x ≠ w := fun e => b2 (e ▸ hyx.symm)
    have f1 := (b4 x (mem_erase.2 ⟨hyx.ne.symm, hxB⟩) hxw hwx).1
    have f2 : deg F (B.erase y) x < deg F B x := by
      refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ (erase_subset _ _))).2
        ⟨y, mem_filter.2 ⟨hy, hyx.symm⟩, fun h => ?_⟩)
      exact (mem_erase.1 (mem_filter.1 h).1).1 rfl
    have := hBdeg x hxB hxw
    omega
  obtain ⟨U, hU, D, hD, hDne, hUD, _, hDc, hDU⟩ := min_cut hcon r (cut_root hcon h2)
  have hDn : ∀ z ∈ W, c z ∈ D → deg F W z + 1 ≤ m := fun z hz hzD =>
    nrm z hz (hDc _ hzD).1 fun e => hwA (e ▸ hD hzD)
  obtain ⟨c', p', g1, g2, g3, g4⟩ := h.gen2 hno hq1 hq hBk hD hDne hDc hw hBn hDn hys
    (fun hle z hz hzD => by
      have h1 := h.cut_bound (Subset.refl _) hU hD hUD hz hzD (hDU _ hzD)
      have := hDn z hz hzD
      rw [← hA, ← hB] at h1 ⊢
      omega)
  have := hmax c' ⟨p', g1, g2, g3.trans hS⟩
  exact absurd this (not_le.2 g4)

/-- one full class plus an equitable colouring of the rest -/
theorem equit_of_class {K Y : Finset α} {d : α → ℕ} (hm : 1 ≤ m)
    (hcov : ∀ v, (v ∈ Y ∨ v ∈ K) ↔ v ∈ W) (hdis : ∀ v ∈ K, v ∉ Y)
    (hK : ∀ a ∈ K, ∀ b ∈ K, ¬ F.Adj a b) (hKk : K.card = k) (hd : Equit F Y (m - 1) k d) :
    ∃ c, Equit F W m k c := by
  obtain ⟨c', h1, _⟩ := change_in (F := F) (W := W) (k := k) (r := 0) (p' := 0) (J := {0})
    (I := fun _ => K) (by omega : 0 < m) (mem_singleton_self 0)
    (singleton_subset_iff.2 (mem_range.2 (by omega)))
    (by rw [card_singleton]; omega) (fun v => by simpa using hcov v) (fun _ _ => hdis)
    (fun i hi j hj _ _ _ => (mem_singleton.1 hi).trans (mem_singleton.1 hj).symm)
    (fun _ _ => hK) (mem_singleton_self 0) (fun j _ => by rw [hKk]) hd
  exact h1.finish .refl

/-- **Take `w` out of a root.** `y` is adjacent to `w` and to no other vertex of `S`; the rest is
colourable; one vertex `b` may have large degree. -/
theorem swap_root' {w y : α} (b : α) (hm : 2 ≤ m) (hr : r < m) (hSW : S ⊆ W)
    (hwS : w ∈ S)
    (hSk : S.card + 1 = k) (hSi : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b)
    (hn : ∀ v ∈ W, v ∉ S → v ≠ b → deg F W v + 1 ≤ m) (hwd : deg F W w + 3 ≤ 2 * m)
    (hd : ∃ d, Equit F ((W \ S).erase y) (m - 1) k d) (hy : y ∈ W) (hyS : y ∉ S) (hyw : F.Adj y w)
    (huniq : ∀ s ∈ S, F.Adj y s → s = w) (hno : ¬ ∃ c, Equit F W m k c) :
    ∃ c, Stt F W m k r (insert y (S.erase w)) c := by
  set S' := insert y (S.erase w) with hS'
  set Y := (W \ S).erase y with hY
  have hwW := hSW hwS
  have hyR : y ∈ W \ S := mem_sdiff.2 ⟨hy, hyS⟩
  have memY : ∀ v, v ∈ Y ↔ v ≠ y ∧ v ∈ W ∧ v ∉ S := fun v => by rw [hY, mem_erase, mem_sdiff]
  have memS' : ∀ v, v ∈ S' ↔ v = y ∨ (v ≠ w ∧ v ∈ S) := fun v => by
    rw [hS', mem_insert, mem_erase]
  have hYW : Y ⊆ W := (erase_subset _ _).trans sdiff_subset
  have indS' : ∀ a ∈ S', ∀ b ∈ S', ¬ F.Adj a b := by
    have yy : ∀ b, (b ≠ w ∧ b ∈ S) → ¬ F.Adj y b := fun b hb h => hb.1 (huniq b hb.2 h)
    intro a ha b hb hab
    rcases (memS' a).1 ha with ha' | ha' <;> rcases (memS' b).1 hb with hb' | hb'
    · exact hab.ne (ha'.trans hb'.symm)
    · exact yy b hb' (ha' ▸ hab)
    · exact yy a ha' (hb' ▸ hab.symm)
    · exact hSi a ha'.2 b hb'.2 hab
  have cardS' : S'.card + 1 = k := by
    rw [hS', card_insert_of_notMem (fun h => hyS (mem_of_mem_erase h)), card_erase_add_one hwS, hSk]
  obtain ⟨d, hd⟩ := hd
  have hwY : w ∉ Y := fun h => ((memY w).1 h).2.2 hwS
  have hyY : y ∉ Y := notMem_erase _ _
  have hdw : deg F Y w + 2 ≤ 2 * (m - 1) := by
    have : deg F Y w < deg F W w := by
      refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ hYW)).2
        ⟨y, mem_filter.2 ⟨hy, hyw.symm⟩, fun h => hyY (mem_filter.1 h).1⟩)
    omega
  have hyne : y ≠ w := hyw.ne
  have hov : ∃ d' n0, Over F (insert w Y) (m - 1) k n0 d' := by
    rcases insert_swap_avoid b hd hwY hdw with hov | ⟨x, hx, hxb, hwx, d', hd'⟩
    · exact hov
    obtain ⟨hxy, hxW, hxS⟩ := (memY x).1 hx
    have hxw : x ≠ w := hwx.ne.symm
    have hxS' : x ∉ S' := fun h => ((memS' x).1 h).elim hxy fun h => hxS h.2
    by_cases hnb : ∃ t ∈ S', F.Adj x t
    · obtain ⟨t, ht, hxt⟩ := hnb
      have htn : t ∉ insert w (Y.erase x) := by
        intro hc
        rcases mem_insert.1 hc with e | e
        · rcases (memS' t).1 ht with e' | e'
          · exact hyne (e'.symm.trans e)
          · exact e'.1 e
        · have e1 := (memY t).1 (mem_of_mem_erase e)
          rcases (memS' t).1 ht with e' | e'
          · exact e1.1 e'
          · exact e1.2.2 e'.2
      have htW : t ∈ W := ((memS' t).1 ht).elim (fun e => e ▸ hy) fun e => hSW e.2
      have hdx : deg F (insert w (Y.erase x)) x < m - 1 := by
        have : deg F (insert w (Y.erase x)) x < deg F W x := by
          refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _
            (insert_subset hwW ((erase_subset _ _).trans hYW)))).2
            ⟨t, mem_filter.2 ⟨htW, hxt⟩, fun h => htn (mem_filter.1 h).1⟩)
        have := hn x hxW hxS hxb
        omega
      have e : insert x (insert w (Y.erase x)) = insert w Y := by
        rw [insert_comm, insert_erase hx]
      rw [← e]
      refine insert_free hd' (fun hc => ?_) hdx
      rcases mem_insert.1 hc with e | e
      · exact hxw e
      · exact notMem_erase _ _ e
    · push Not at hnb
      refine absurd (equit_of_class (K := insert x S') (Y := insert w (Y.erase x)) (by omega)
        (fun v => ?_) (fun v hv hv' => ?_) ?_ ?_ hd') hno
      · rw [mem_insert, mem_insert, mem_erase, memY, memS']
        constructor
        · rintro ((h | h) | (h | h | h))
          · exact h ▸ hwW
          · exact h.2.2.1
          · exact h ▸ hxW
          · exact h ▸ hy
          · exact hSW h.2
        · intro hv
          by_cases e1 : v = w
          · exact Or.inl (Or.inl e1)
          by_cases e2 : v = x
          · exact Or.inr (Or.inl e2)
          by_cases e3 : v = y
          · exact Or.inr (Or.inr (Or.inl e3))
          by_cases e4 : v ∈ S
          · exact Or.inr (Or.inr (Or.inr ⟨e1, e4⟩))
          · exact Or.inl (Or.inr ⟨e2, e3, hv, e4⟩)
      · rw [mem_insert, mem_erase, memY] at hv'
        rw [mem_insert, memS'] at hv
        rcases hv with e | e | e <;> rcases hv' with e' | e'
        · exact hxw (e.symm.trans e')
        · exact e'.1 e
        · exact hyne (e.symm.trans e')
        · exact e'.2.1 e
        · exact e.1 e'
        · exact e'.2.2.2 e.2
      · intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact hab.ne (ha'.trans hb'.symm)
        · exact hnb b hb' (ha' ▸ hab)
        · exact hnb a ha' (hb' ▸ hab.symm)
        · exact indS' a ha' b hb' hab
      · rw [card_insert_of_notMem hxS', cardS']
  obtain ⟨d', n0, hd'⟩ := hov
  refine stt_of_over (q := m - 1) (by omega) hr (fun v => ?_) (fun v hv hv' => ?_) indS' cardS' hd'
  · rw [mem_insert, memY, memS']
    constructor
    · rintro ((h | h) | (h | h))
      · exact h ▸ hwW
      · exact h.2.1
      · exact h ▸ hy
      · exact hSW h.2
    · intro hv
      by_cases e1 : v = w
      · exact Or.inl (Or.inl e1)
      by_cases e3 : v = y
      · exact Or.inr (Or.inl e3)
      by_cases e4 : v ∈ S
      · exact Or.inr (Or.inr ⟨e1, e4⟩)
      · exact Or.inl (Or.inr ⟨e3, hv, e4⟩)
  · rw [mem_insert, memY] at hv'
    rw [memS'] at hv
    rcases hv with e | e <;> rcases hv' with e' | e'
    · exact hyne (e.symm.trans e')
    · exact e'.1 e
    · exact e.1 e'
    · exact e'.2.2 e.2

/-- the size of the rest after removing a root and one more vertex -/
theorem card_rest {y : α} (hW : W.card = k * m) (hm : 1 ≤ m) (hSW : S ⊆ W) (hSk : S.card + 1 = k)
    (hy : y ∈ W) (hyS : y ∉ S) : ((W \ S).erase y).card = k * (m - 1) := by
  rw [card_erase_of_mem (mem_sdiff.2 ⟨hy, hyS⟩), card_sdiff_of_subset hSW, hW]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ]
  omega

/-- a vertex dominated by `S` loses a neighbour -/
theorem deg_rest {y v : α} (hSW : S ⊆ W) (hv : ∃ s ∈ S, F.Adj v s) :
    deg F ((W \ S).erase y) v < deg F W v := by
  obtain ⟨t, htS, hvt⟩ := hv
  refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _
    ((erase_subset _ _).trans sdiff_subset))).2 ⟨t, mem_filter.2 ⟨hSW htS, hvt⟩, fun h => ?_⟩)
  exact (mem_sdiff.1 (mem_of_mem_erase (mem_filter.1 h).1)).2 htS

/-- **Theorem F (two high vertices).** -/
theorem twoHigh (m k : ℕ) (F : SimpleGraph α) (W : Finset α) (u w : α) (huw : u ≠ w)
    (hW : W.card = k * m) (hu : deg F W u + 2 ≤ 2 * m) (hw : deg F W w + 3 ≤ 2 * m)
    (hn : ∀ v ∈ W, v ≠ u → v ≠ w → deg F W v + 1 ≤ m) : ∃ c, Equit F W m k c := by
  induction h : ∑ v ∈ W, deg F W v using Nat.strong_induction_on generalizing F with
  | _ e ih =>
    by_cases hsw : w ∉ W ∨ deg F W w + 1 ≤ m
    · refine oneHigh m k F W u hW hu fun v hv hvu => ?_
      by_cases hvw : v = w
      · exact hsw.elim (fun h => absurd (hvw ▸ hv) h) (fun h => hvw ▸ h)
      · exact hn v hv hvu hvw
    by_cases hsu : u ∉ W ∨ deg F W u + 1 ≤ m
    · refine oneHigh m k F W w hW (by omega) fun v hv hvw => ?_
      by_cases hvu : v = u
      · exact hsu.elim (fun h => absurd (hvu ▸ hv) h) (fun h => hvu ▸ h)
      · exact hn v hv hvu hvw
    push Not at hsw hsu
    obtain ⟨hwW, hwbig⟩ := hsw
    obtain ⟨huW, hubig⟩ := hsu
    by_contra hno
    obtain ⟨x, hx, hxw⟩ : ∃ x ∈ W.filter (F.Adj u), x ≠ w := by
      refine exists_mem_ne ?_ w
      change 1 < deg F W u
      omega
    obtain ⟨hxW, hux⟩ := mem_filter.1 hx
    obtain ⟨F', h1, _, h3, h4, h5⟩ := del_edge huW hxW hux
    have hc := ih _ (h ▸ h3) F' (by have := h1 u; omega) (by have := h1 w; omega)
      (fun v hv a b => by have := h1 v; have := hn v hv a b; omega) rfl
    obtain ⟨S, hSW, huS, hxS, hSk, hSi, hst⟩ := start (r := 0) huW hxW hux h4 h5 hc
      (hn x hxW hux.ne.symm hxw) (by omega) hno
    -- a root containing `u` but not `w`
    have finish : ∀ S ⊆ W, u ∈ S → w ∉ S → S.card + 1 = k → (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) →
        (∃ c, Stt F W m k 0 S c) → False := by
      intro S hSW huS hwS hSk hSi hst
      refine hno (main2 hwW hwS (fun v hv hvS hvw => hn v hv (fun e => hvS (e ▸ huS)) hvw) hw hst ?_)
      by_contra hdom
      push Not at hdom
      have d1 := dom_le hSW hSi hdom
      have d2 := sum_deg_le (m := m) (b := 2 * (m - 1)) huS hSk
        (fun s hs hsu => hn s (hSW hs) hsu fun e => hwS (e ▸ hs)) (by omega)
      rw [card_sdiff_of_subset hSW, hW] at d1
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hk : 2 ≤ k := by have := card_pos.2 ⟨u, huS⟩; omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have e1 : (k' + 2) * (m' + 1) = k' * m' + 2 * m' + k' + 2 := by ring
      simp only [Nat.add_sub_cancel] at d2
      omega
    by_cases hwS : w ∈ S
    swap
    · exact finish S hSW huS hwS hSk hSi hst
    have nS : ∀ v ∈ W, v ∉ S → deg F W v + 1 ≤ m := fun v hv hvS =>
      hn v hv (fun e => hvS (e ▸ huS)) (fun e => hvS (e ▸ hwS))
    have hdom : ∀ y ∈ W, y ∉ S → ∃ s ∈ S, F.Adj y s := by
      by_contra hcon
      push Not at hcon
      exact hno (main1 hst nS hcon)
    have huSe : u ∈ S.erase w := mem_erase.2 ⟨huw, huS⟩
    obtain ⟨y, hyW, hyS, hyn⟩ : ∃ y ∈ W, y ∉ S ∧ ∀ s ∈ S.erase w, ¬ F.Adj y s := by
      by_contra hcon
      push Not at hcon
      have d1 := dom_le (F := F) (W := W.erase w) (S := S.erase w) (erase_subset_erase _ hSW)
        (fun a ha b hb => hSi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (fun y hy hyS => by
          obtain ⟨hyw, hy⟩ := mem_erase.1 hy
          exact hcon y hy fun h => hyS (mem_erase.2 ⟨hyw, h⟩))
      have e0 : (W.erase w \ S.erase w).card = W.card - S.card := by
        rw [card_sdiff_of_subset (erase_subset_erase _ hSW), card_erase_of_mem hwW,
          card_erase_of_mem hwS]
        have := card_pos.2 ⟨w, hwS⟩
        have := card_le_card hSW
        omega
      have dm : ∀ v, deg F (W.erase w) v ≤ deg F W v := fun v =>
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have d2 := sum_deg_le (F := F) (W := W.erase w) (k := k - 1) (m := m) (b := 2 * (m - 1)) huSe
        (by rw [card_erase_add_one hwS]; omega)
        (fun s hs hsu => by
          obtain ⟨hsw, hs⟩ := mem_erase.1 hs
          have := dm s
          have := hn s (hSW hs) hsu hsw
          omega) (by have := dm u; omega)
      rw [e0, hW] at d1
      have hk : 3 ≤ k := by
        have := card_pos.2 ⟨u, huSe⟩
        rw [card_erase_of_mem hwS] at this
        omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      have e1 : (k' + 3) * (m' + 1) = k' * m' + 3 * m' + k' + 3 := by ring
      simp only [Nat.add_sub_cancel, show k' + 3 - 1 - 2 = k' by omega] at d2
      omega
    have hyu : ∀ s ∈ S, F.Adj y s → s = w := fun s hs hadj => by
      by_contra hne
      exact hyn s (mem_erase.2 ⟨hne, hs⟩) hadj
    obtain ⟨s, hs, hys⟩ := hdom y hyW hyS
    have hyw : F.Adj y w := hyu s hs hys ▸ hys
    have hst' := swap_root' (r := 0) w (by omega) (by omega) hSW hwS hSk hSi
      (fun v hv hvS _ => nS v hv hvS) hw
      (hs_all α (m - 1) F _ k (card_rest hW (by omega) hSW hSk hyW hyS) fun v hv => by
        obtain ⟨hvW, hvS⟩ := mem_sdiff.1 (mem_of_mem_erase hv)
        have := deg_rest (y := y) hSW (hdom v hvW hvS)
        have := nS v hvW hvS
        omega) hyW hyS hyw hyu hno
    refine finish (insert y (S.erase w)) (insert_subset hyW ((erase_subset _ _).trans hSW))
      (mem_insert_of_mem huSe) (fun h => ?_) ?_ ?_ hst'
    · rcases mem_insert.1 h with e | e
      · exact hyS (e ▸ hwS)
      · exact notMem_erase _ _ e
    · rw [card_insert_of_notMem (fun h => hyS (mem_of_mem_erase h)), card_erase_add_one hwS, hSk]
    · intro a ha b hb hab
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact hab.ne (ha'.trans hb'.symm)
      · exact hyn b hb' (ha' ▸ hab)
      · exact hyn a ha' (hb' ▸ hab.symm)
      · exact hSi a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab

end CliqueFactors

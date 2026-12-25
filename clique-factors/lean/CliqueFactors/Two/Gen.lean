import CliqueFactors.Two.Count

/-!
# Two deficient vertices, part 5: gaining an accessible class
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W : Finset α} {c : α → ℕ} {m k r p : ℕ}

/-- `z` is the only neighbour of `y` in the class of `z` -/
def Sol (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (z y : α) : Prop :=
  SoloIn F (cls W c (c z)) z y

section
variable (h : Big F W m k r p c) (hno : ¬ ∃ c, Equit F W m k c)
include h

theorem Big.bk_subset : Bk W c (Acc F W c m r) ⊆ W := filter_subset _ _

theorem Big.not_bk {j : ℕ} (hj : j ∈ Acc F W c m r) {v : α} (hv : v ∈ cls W c j) :
    v ∉ Bk W c (Acc F W c m r) := fun hvB => (mem_bk.1 hvB).2 ((mem_cls.1 hv).2 ▸ hj)

/-- every `y` outside has many solo partners in the classes of `D` -/
theorem Big.solo_lower {q x : ℕ} (hq : q + (Acc F W c m r).card = m) {D : Finset ℕ}
    (hD : D ⊆ Acc F W c m r) {y : α} (hy : y ∈ Bk W c (Acc F W c m r))
    (hdeg : deg F W y + 1 ≤ m)
    (hx : x = 0 ∨ ∃ j ∈ Acc F W c m r, j ∉ D ∧ 1 + x ≤ nb F W c y j) :
    D.card + x + 1 + deg F (Bk W c (Acc F W c m r)) y ≤
      (W.filter fun z => c z ∈ D ∧ Sol F W c z y).card + q := by
  set A := Acc F W c m r with hA
  have h2 : (A.card - D.card) + x ≤ ∑ j ∈ A \ D, nb F W c y j := by
    have e : (A \ D).card = A.card - D.card := card_sdiff_of_subset hD
    rcases hx with hx | ⟨j0, hj0, hj0D, hx⟩
    · rw [hx, add_zero, ← e, card_eq_sum_ones]
      exact sum_le_sum fun j hj => nb_pos (h.nb_bk hy (mem_sdiff.1 hj).1)
    · have hmem : j0 ∈ A \ D := mem_sdiff.2 ⟨hj0, hj0D⟩
      rw [← e, ← add_sum_erase _ _ hmem, ← card_erase_add_one hmem]
      have : ((A \ D).erase j0).card ≤ ∑ j ∈ (A \ D).erase j0, nb F W c y j := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun j hj =>
          nb_pos (h.nb_bk hy (mem_sdiff.1 (mem_of_mem_erase hj)).1)
      omega
  set Sy := W.filter fun z => c z ∈ D ∧ Sol F W c z y with hSy
  have h3 : D.card * 2 ≤ ∑ j ∈ D, nb F W c y j + Sy.card := by
    have hfib : Sy.card = ∑ j ∈ D, (Sy.filter fun z => c z = j).card :=
      card_eq_sum_card_fiberwise (f := c) fun z hz => mem_coe.2 (mem_filter.1 hz).2.1
    rw [hfib, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨w, hw, hadj⟩ := h.nb_bk hy (hD hj)
    have h1 : 1 ≤ nb F W c y j := nb_pos ⟨w, hw, hadj⟩
    obtain ⟨hwW, hcw⟩ := mem_cls.1 hw
    by_contra hlt
    have hnb1 : ((cls W c j).filter (F.Adj y)).card ≤ 1 := by
      change nb F W c y j ≤ 1
      omega
    have hsolo : Sol F W c w y := by
      refine ⟨hadj, fun v hv hyv => ?_⟩
      rw [hcw] at hv
      exact card_le_one.1 hnb1 v (mem_filter.2 ⟨hv, hyv⟩) w (mem_filter.2 ⟨hw, hadj⟩)
    have : 1 ≤ (Sy.filter fun z => c z = j).card :=
      card_pos.2 ⟨w, mem_filter.2 ⟨mem_filter.2 ⟨hwW, hcw ▸ hj, hsolo⟩, hcw⟩⟩
    omega
  have h4 := sum_sdiff (f := nb F W c y) hD
  have h5 := h.split y
  have h6 : D.card ≤ A.card := card_le_card hD
  rw [← hA] at h5
  omega

include hno

theorem Big.half_class {q i : ℕ} (hq1 : 1 ≤ q)
    (hBk : (Bk W c (Acc F W c m r)).card = q * k + 1)
    (hi : i ∈ Acc F W c m r) (hir : i ≠ r) (ys : α)
    (h1 : ∀ z ∈ cls W c i, ∀ y ∈ Bk W c (Acc F W c m r), y ≠ ys → SoloIn F (cls W c i) z y →
      deg F (Bk W c (Acc F W c m r)) z ≤ q)
    (h2 : ∀ z ∈ cls W c i, deg F (Bk W c (Acc F W c m r)) z ≤ 2 * q) : False := by
  set B := Bk W c (Acc F W c m r) with hB
  have hc := half_count (F := F) (B := B) (V := cls W c i) (fun y => y = ys)
    (fun y hy => h.nb_bk hy hi)
  have e1 : (B.filter fun y => y = ys).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  have e2 : ∑ z ∈ cls W c i,
      (deg F B z + (B.filter fun y => SoloIn F (cls W c i) z y ∧ ¬ y = ys).card)
      ≤ (cls W c i).card * (2 * q) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    rcases (B.filter fun y => SoloIn F (cls W c i) z y ∧ ¬ y = ys).eq_empty_or_nonempty with h | h
    · rw [h, card_empty]; exact h2 z hz
    · obtain ⟨y, hy⟩ := h
      obtain ⟨hyB, hs, hne⟩ := mem_filter.1 hy
      have h3 := h1 z hz y hyB hne hs
      have : (B.filter fun y => SoloIn F (cls W c i) z y ∧ ¬ y = ys).card ≤ deg F B z :=
        card_le_card fun y hy => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hy
          exact mem_filter.2 ⟨h1, h2.1.1.symm⟩
      omega
  rw [h.card_acc' hno hi hir] at e2
  have e3 : k * (2 * q) = 2 * (q * k) := by ring
  rw [hBk] at hc
  omega

/-- **Gain.** If `z` in class `i` is solo for two non-adjacent vertices, swap it out. -/
theorem Big.gain {q i X : ℕ} {P : Finset ℕ} (hq : q + (Acc F W c m r).card = m)
    (hi : i ∈ Acc F W c m r) (hir : i ≠ r)
    (hP : Conn (Arc F W c) r P) (hPA : P ⊆ Acc F W c m r) (hiP : i ∉ P)
    {z y1 y2 v : α} (hz : z ∈ cls W c i)
    (hzq : deg F (Bk W c (Acc F W c m r)) z ≤ q)
    (hy1 : y1 ∈ Bk W c (Acc F W c m r)) (hy2 : y2 ∈ Bk W c (Acc F W c m r))
    (hs1 : SoloIn F (cls W c i) z y1) (hs2 : SoloIn F (cls W c i) z y2)
    (h12 : y1 ≠ y2) (hnadj : ¬ F.Adj y1 y2)
    (hd : ∃ d, Equit F ((Bk W c (Acc F W c m r)).erase y1) q k d)
    (hX : X ∈ P) (hv : v ∈ cls W c i) (hvz : v ≠ z) (hvX : ∀ w ∈ cls W c X, ¬ F.Adj v w) :
    ∃ c' p', p' ≠ r ∧ Big F W m k r p' c' ∧
      cls W c' i = insert y1 ((cls W c i).erase z) ∧
      (∀ j ∈ Acc F W c m r, j ≠ i → cls W c' j = cls W c j) ∧
      c' y2 ∉ Acc F W c m r ∧ insert (c' y2) (insert i P) ⊆ Acc F W c' m r := by
  set B := Bk W c (Acc F W c m r) with hB
  obtain ⟨d, hd⟩ := hd
  have hzB : z ∉ B := h.not_bk hi hz
  have hy1i : y1 ∉ cls W c i := fun h' => h.not_bk hi h' hy1
  obtain ⟨d', n0, hd'⟩ := insert_free (F := F) (z := z) hd
    (fun h => hzB (mem_of_mem_erase h)) (by
      have hsub : insert y1 ((B.erase y1).filter (F.Adj z)) ⊆ B.filter (F.Adj z) := insert_subset
        (mem_filter.2 ⟨hy1, hs1.1.symm⟩) (filter_subset_filter _ (erase_subset _ _))
      have := card_le_card hsub
      rw [card_insert_of_notMem (fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl)] at this
      exact lt_of_lt_of_le this hzq)
  have I0ind : ∀ a ∈ insert y1 ((cls W c i).erase z), ∀ b ∈ insert y1 ((cls W c i).erase z),
      ¬ F.Adj a b := by
    have yy : ∀ b ∈ (cls W c i).erase z, ¬ F.Adj y1 b := fun b hb hadj =>
      (mem_erase.1 hb).1 (hs1.2 b (mem_erase.1 hb).2 hadj)
    intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact hab.ne (ha'.trans hb'.symm)
    · exact yy b hb' (ha' ▸ hab)
    · exact yy a ha' (hb' ▸ hab.symm)
    · exact h.indep a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
  obtain ⟨c', p', g1, g2, g3, g4, g5, _⟩ := h.replace hno (I0 := insert y1 ((cls W c i).erase z))
    (Y := insert z (B.erase y1)) hq hi hir
    (by
      intro v
      rw [mem_insert, mem_insert, mem_erase, mem_erase]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inr (h ▸ hy1)
        · exact Or.inl h.2
        · exact Or.inl (h ▸ hz)
        · exact Or.inr h.2
      · rintro (h | h)
        · by_cases hvz : v = z
          · exact Or.inr (Or.inl hvz)
          · exact Or.inl (Or.inr ⟨hvz, h⟩)
        · by_cases hvy : v = y1
          · exact Or.inl (Or.inl hvy)
          · exact Or.inr (Or.inr ⟨hvy, h⟩))
    (by
      intro v hv hv'
      rcases mem_insert.1 hv with h1 | h1 <;> rcases mem_insert.1 hv' with h2 | h2
      · exact hzB ((h1.symm.trans h2) ▸ hy1)
      · exact (mem_erase.1 h2).1 h1
      · exact (mem_erase.1 h1).1 h2
      · exact h.not_bk hi (mem_of_mem_erase h1) (mem_of_mem_erase h2))
    I0ind
    (by rw [card_insert_of_notMem (fun h => hy1i (mem_of_mem_erase h)), card_erase_add_one hz,
      h.card_acc' hno hi hir]) hd'
  have hy2Y : y2 ∈ insert z (B.erase y1) := mem_insert_of_mem (mem_erase.2 ⟨h12.symm, hy2⟩)
  have := replace_gain hi (insert_subset (mem_cls.1 hz).1 ((erase_subset _ _).trans h.bk_subset))
    g2 g3 g4 g5 hP hPA hiP hX (mem_insert_of_mem (mem_erase.2 ⟨hvz, hv⟩)) hvX hy2Y
    (by
      intro w hw hadj
      rcases mem_insert.1 hw with h1 | h1
      · exact hnadj (h1 ▸ hadj.symm)
      · exact (mem_erase.1 h1).1 (hs2.2 w (mem_erase.1 h1).2 hadj))
  exact ⟨c', p', fun e => g1 (e ▸ h.root_mem), g2, g3, g4, g5 y2 hy2Y, this.1⟩

/-- `z` solo in a removable class `i` has neighbours in all other accessible classes -/
theorem Big.solo_all {q i : ℕ} (hq : q + (Acc F W c m r).card = m)
    (hi : i ∈ Acc F W c m r) (hcon : Conn (Arc F W c) r ((Acc F W c m r).erase i))
    {z y : α} (hz : z ∈ cls W c i) (hy : y ∈ Bk W c (Acc F W c m r))
    (hs : SoloIn F (cls W c i) z y)
    (hd : ∃ d, Equit F ((Bk W c (Acc F W c m r)).erase y) q k d) :
    ∀ X ∈ (Acc F W c m r).erase i, ∃ w ∈ cls W c X, F.Adj z w := fun _ hX =>
  h.solo_nb hno hcon (erase_subset _ _) (notMem_erase _ _) hq hy hd hi hz hs.2 hX

omit hno in
theorem Big.deg_le_of_all {q i : ℕ} (hq : q + (Acc F W c m r).card = m) (hi : i ∈ Acc F W c m r)
    {z : α} (hdeg : deg F W z + 1 ≤ m)
    (hall : ∀ X ∈ (Acc F W c m r).erase i, ∃ w ∈ cls W c X, F.Adj z w) :
    deg F (Bk W c (Acc F W c m r)) z ≤ q := by
  have := h.lower (erase_subset _ _) hall
  rw [card_erase_of_mem hi] at this
  have := card_pos.2 ⟨i, hi⟩
  omega

/-- a removable class can be used for the gain step -/
theorem Big.gain_all {q i : ℕ} (hq : q + (Acc F W c m r).card = m)
    (hi : i ∈ Acc F W c m r) (hir : i ≠ r) (hcon : Conn (Arc F W c) r ((Acc F W c m r).erase i))
    {z y1 y2 : α} (hz : z ∈ cls W c i) (hdeg : deg F W z + 1 ≤ m)
    (hy1 : y1 ∈ Bk W c (Acc F W c m r)) (hy2 : y2 ∈ Bk W c (Acc F W c m r))
    (hs1 : SoloIn F (cls W c i) z y1) (hs2 : SoloIn F (cls W c i) z y2)
    (h12 : y1 ≠ y2) (hnadj : ¬ F.Adj y1 y2)
    (hd : ∃ d, Equit F ((Bk W c (Acc F W c m r)).erase y1) q k d) :
    ∃ c' p', p' ≠ r ∧ Big F W m k r p' c' ∧ cls W c' r = cls W c r ∧
      (Acc F W c m r).card < (Acc F W c' m r).card ∧
      ∀ w ∈ W, c w ∈ Acc F W c m r → c w ≠ i → c' w ∈ Acc F W c' m r := by
  have hall := h.solo_all hno hq hi hcon hz hy1 hs1 hd
  obtain ⟨X, hX, hiX⟩ := exists_out (acc_conn h.rm h.lt) hi hir
  have hXe : X ∈ (Acc F W c m r).erase i := mem_erase.2 (mem_rem.1 hX).1
  obtain ⟨_, v, hv, hvX⟩ := arc_iff.1 hiX
  obtain ⟨c', p', g1, g2, g3, g4, g5, g6⟩ := h.gain hno hq hi hir hcon (erase_subset _ _)
    (notMem_erase _ _) hz (h.deg_le_of_all hq hi hdeg hall) hy1 hy2 hs1 hs2 h12 hnadj hd hXe hv
    (fun e => by obtain ⟨w, hw, hadj⟩ := hall X hXe; exact hvX w hw (e ▸ hadj)) hvX
  rw [insert_erase hi] at g6
  refine ⟨c', p', g1, g2, g4 r h.root_mem hir.symm, ?_, fun w hw hcw hwi => ?_⟩
  · have := card_le_card g6
    rw [card_insert_of_notMem g5] at this
    omega
  · have : w ∈ cls W c' (c w) := by rw [g4 _ hcw hwi]; exact mem_cls.2 ⟨hw, rfl⟩
    rw [(mem_cls.1 this).2]
    exact g6 (mem_insert_of_mem hcw)

/-- the vertices in the classes of `D` -/
theorem Big.card_classes {D : Finset ℕ} (hD : D ⊆ Acc F W c m r) (hDr : ∀ i ∈ D, i ≠ r) :
    (W.filter fun z => c z ∈ D).card = D.card * k := by
  rw [card_eq_sum_card_fiberwise (f := c) (t := D) fun z hz => mem_coe.2 (mem_filter.1 hz).2,
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun j hj => ?_
  rw [← h.card_acc' hno (hD hj) (hDr j hj)]
  congr 1
  ext v
  rw [mem_filter, mem_filter, mem_cls]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hj⟩, h.2⟩⟩

/-- **Gain step, no high vertex outside.** -/
theorem Big.gen1 {q : ℕ} (hq1 : 1 ≤ q) (hq : q + (Acc F W c m r).card = m)
    (hBk : (Bk W c (Acc F W c m r)).card = q * k + 1)
    {D : Finset ℕ} (hD : D ⊆ Acc F W c m r) (hDne : D.Nonempty)
    (hDc : ∀ i ∈ D, i ≠ r ∧ Conn (Arc F W c) r ((Acc F W c m r).erase i))
    (hBn : ∀ y ∈ Bk W c (Acc F W c m r), deg F W y + 1 ≤ m)
    (hDn : ∀ z ∈ W, c z ∈ D → deg F W z + 1 ≤ m)
    (hhalf : D.card < q → ∀ z ∈ W, c z ∈ D → deg F (Bk W c (Acc F W c m r)) z ≤ 2 * q) :
    ∃ c' p', p' ≠ r ∧ Big F W m k r p' c' ∧ cls W c' r = cls W c r ∧
      (Acc F W c m r).card < (Acc F W c' m r).card ∧
      ∀ w ∈ W, c w ∈ Acc F W c m r → c w ∉ D → c' w ∈ Acc F W c' m r := by
  set B := Bk W c (Acc F W c m r) with hB
  have hBdeg : ∀ y ∈ B, deg F B y + 1 ≤ q := fun y hy => by
    have h1 := h.lower (Subset.refl _) fun j hj => h.nb_bk hy hj
    have h2 := hBn y hy
    rw [← hB] at h1
    omega
  have dagger : ∀ y ∈ B, ∃ d, Equit F (B.erase y) q k d := fun y hy => by
    refine hs_all α q F (B.erase y) k ?_ fun v hv => ?_
    · rw [card_erase_of_mem hy, hBk, Nat.add_sub_cancel, mul_comm]
    · have h1 : deg F (B.erase y) v ≤ deg F B v :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have := hBdeg v (mem_of_mem_erase hv)
      omega
  have hqD : q ≤ D.card := by
    by_contra hlt
    obtain ⟨i, hi⟩ := hDne
    obtain ⟨y0, hy0⟩ : B.Nonempty := card_pos.1 (by omega)
    refine h.half_class hno hq1 hBk (hD hi) (hDc i hi).1 (Classical.choice ⟨y0⟩)
      (fun z hz y hy _ hs => ?_) fun z hz => ?_
    · obtain ⟨hzW, hcz⟩ := mem_cls.1 hz
      exact h.deg_le_of_all hq (hD hi) (hDn z hzW (hcz ▸ hi))
        (h.solo_all hno hq (hD hi) (hDc i hi).2 hz hy hs (dagger y hy))
    · obtain ⟨hzW, hcz⟩ := mem_cls.1 hz
      exact hhalf (by omega) z hzW (hcz ▸ hi)
  obtain ⟨z, hz, y1, hy1, y2, hy2, hs1, hs2, h12, hnadj⟩ : ∃ z ∈ W.filter (fun z => c z ∈ D),
      ∃ y1 ∈ B, ∃ y2 ∈ B, Sol F W c z y1 ∧ Sol F W c z y2 ∧ y1 ≠ y2 ∧ ¬ F.Adj y1 y2 := by
    by_contra hcl
    push Not at hcl
    have := (clique_count (F := F) (B := B) (B0 := B) (G := Sol F W c) (Subset.refl _) hqD hq1
      hBdeg (fun y hy => by
        have := h.solo_lower (x := 0) hq hD hy (hBn y hy) (Or.inl rfl)
        rw [filter_filter]
        rw [← hB] at this
        omega) hcl).1
    rw [h.card_classes hno hD fun i hi => (hDc i hi).1, hBk] at this
    have e : (q * k + 1) * D.card = D.card * k * q + D.card := by ring
    have := card_pos.2 hDne
    omega
  obtain ⟨hzW, hzD⟩ := mem_filter.1 hz
  obtain ⟨c', p', g1, g2, g3, g4, g5⟩ := h.gain_all hno hq (hD hzD) (hDc _ hzD).1 (hDc _ hzD).2
    (mem_cls.2 ⟨hzW, rfl⟩) (hDn z hzW hzD) hy1 hy2 hs1 hs2 h12 hnadj (dagger y1 hy1)
  exact ⟨c', p', g1, g2, g3, g4, fun w hw h1 h2 => g5 w hw h1 fun e => h2 (e ▸ hzD)⟩

/-- **Gain step with one high vertex `w` outside**, when `B - y` is colourable for all but possibly
one vertex `ys`. -/
theorem Big.gen2 {q : ℕ} (hq1 : 1 ≤ q) (hq : q + (Acc F W c m r).card = m)
    (hBk : (Bk W c (Acc F W c m r)).card = q * k + 1)
    {D : Finset ℕ} (hD : D ⊆ Acc F W c m r) (hDne : D.Nonempty)
    (hDc : ∀ i ∈ D, i ≠ r ∧ Conn (Arc F W c) r ((Acc F W c m r).erase i))
    {w ys : α} (hw : w ∈ Bk W c (Acc F W c m r))
    (hBn : ∀ y ∈ Bk W c (Acc F W c m r), y ≠ w → deg F W y + 1 ≤ m)
    (hDn : ∀ z ∈ W, c z ∈ D → deg F W z + 1 ≤ m)
    (hys : ∀ y ∈ Bk W c (Acc F W c m r), (y ≠ ys ∨ q < 2) →
      ∃ d, Equit F ((Bk W c (Acc F W c m r)).erase y) q k d)
    (hhalf : D.card ≤ q → ∀ z ∈ W, c z ∈ D → deg F (Bk W c (Acc F W c m r)) z ≤ 2 * q) :
    ∃ c' p', p' ≠ r ∧ Big F W m k r p' c' ∧ cls W c' r = cls W c r ∧
      (Acc F W c m r).card < (Acc F W c' m r).card := by
  set B := Bk W c (Acc F W c m r) with hB
  have hBdeg : ∀ y ∈ B.erase w, deg F B y + 1 ≤ q := fun y hy => by
    obtain ⟨hyw, hy⟩ := mem_erase.1 hy
    have h1 := h.lower (Subset.refl _) fun j hj => h.nb_bk hy hj
    have h2 := hBn y hy hyw
    rw [← hB] at h1
    omega
  have small : ∀ z ∈ W, c z ∈ D → ∀ y ∈ B, (y ≠ ys ∨ q < 2) → Sol F W c z y → deg F B z ≤ q :=
    fun z hz hzD y hy hyy hs => h.deg_le_of_all hq (hD hzD) (hDn z hz hzD)
      (h.solo_all hno hq (hD hzD) (hDc _ hzD).2 (mem_cls.2 ⟨hz, rfl⟩) hy hs (hys y hy hyy))
  have hqD : q < D.card := by
    by_contra hlt
    obtain ⟨i, hi⟩ := hDne
    refine h.half_class hno hq1 hBk (hD hi) (hDc i hi).1 ys
      (fun z hz y hy hne hs => ?_) fun z hz => ?_
    · obtain ⟨hzW, hcz⟩ := mem_cls.1 hz
      exact small z hzW (hcz ▸ hi) y hy (Or.inl hne) (by unfold Sol; rw [hcz]; exact hs)
    · obtain ⟨hzW, hcz⟩ := mem_cls.1 hz
      exact hhalf (by omega) z hzW (hcz ▸ hi)
  obtain ⟨z, hz, y1, hy1, y2, hy2, hs1, hs2, h12, hnadj⟩ : ∃ z ∈ W.filter (fun z => c z ∈ D),
      ∃ y1 ∈ B.erase w, ∃ y2 ∈ B.erase w,
        Sol F W c z y1 ∧ Sol F W c z y2 ∧ y1 ≠ y2 ∧ ¬ F.Adj y1 y2 := by
    by_contra hcl
    push Not at hcl
    have key := (clique_count (F := F) (B := B) (B0 := B.erase w) (G := Sol F W c)
      (erase_subset _ _) hqD.le hq1
      hBdeg (fun y hy => by
        have := h.solo_lower (x := 0) hq hD (mem_of_mem_erase hy)
          (hBn y (mem_of_mem_erase hy) (mem_erase.1 hy).1) (Or.inl rfl)
        rw [filter_filter]
        rw [← hB] at this
        omega) hcl).2
    obtain ⟨i, hi⟩ := hDne
    obtain ⟨z, hz, hwz⟩ := h.nb_bk hw (hD hi)
    obtain ⟨hzW, hcz⟩ := mem_cls.1 hz
    have hzD : c z ∈ D := hcz ▸ hi
    have := key z (mem_filter.2 ⟨hzW, hzD⟩) (by
      by_cases hex : ∃ y ∈ B, (y ≠ ys ∨ q < 2) ∧ Sol F W c z y
      · obtain ⟨y, hy, hyy, hs⟩ := hex
        refine lt_of_lt_of_le (card_lt_card ?_) (small z hzW hzD y hy hyy hs)
        refine (ssubset_iff_of_subset fun y hy => ?_).2 ⟨w, mem_filter.2 ⟨hw, hwz.symm⟩, fun h =>
          (mem_erase.1 (mem_filter.1 h).1).1 rfl⟩
        obtain ⟨h1, h2⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨mem_of_mem_erase h1, h2.1.symm⟩
      · push Not at hex
        have h1 : ((B.erase w).filter fun y => Sol F W c z y).card ≤ 1 := by
          refine card_le_one.2 fun a ha b hb => ?_
          have aux : ∀ a ∈ (B.erase w).filter (fun y => Sol F W c z y), a = ys := fun a ha => by
            by_contra hne
            exact hex a (mem_of_mem_erase (mem_filter.1 ha).1) (Or.inl hne) (mem_filter.1 ha).2
          rw [aux a ha, aux b hb]
        by_cases hq2 : q < 2
        · have : (B.erase w).filter (fun y => Sol F W c z y) = ∅ :=
            filter_eq_empty_iff.2 fun y hy =>
              hex y (mem_of_mem_erase hy) (Or.inr hq2)
          rw [this, card_empty]; omega
        · omega) hqD
    rw [h.card_classes hno hD fun i hi => (hDc i hi).1, card_erase_of_mem hw, hBk,
      Nat.add_sub_cancel] at this
    have e : q * k * D.card = D.card * k * q := by ring
    omega
  obtain ⟨hzW, hzD⟩ := mem_filter.1 hz
  have hy1 := mem_of_mem_erase hy1
  have hy2 := mem_of_mem_erase hy2
  by_cases hy : y1 = ys
  · obtain ⟨c', p', g1, g2, g3, g4, _⟩ := h.gain_all hno hq (hD hzD) (hDc _ hzD).1 (hDc _ hzD).2
      (mem_cls.2 ⟨hzW, rfl⟩) (hDn z hzW hzD) hy2 hy1 hs2 hs1 h12.symm (fun h => hnadj h.symm)
      (hys y2 hy2 (Or.inl fun e => h12 (hy.trans e.symm)))
    exact ⟨c', p', g1, g2, g3, g4⟩
  · obtain ⟨c', p', g1, g2, g3, g4, _⟩ := h.gain_all hno hq (hD hzD) (hDc _ hzD).1 (hDc _ hzD).2
      (mem_cls.2 ⟨hzW, rfl⟩) (hDn z hzW hzD) hy1 hy2 hs1 hs2 h12 hnadj (hys y1 hy1 (Or.inl hy))
    exact ⟨c', p', g1, g2, g3, g4⟩

end

end CliqueFactors

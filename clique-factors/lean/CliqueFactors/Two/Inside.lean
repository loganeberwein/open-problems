import CliqueFactors.Two.Base

/-!
# Two deficient vertices, part 7: the second high vertex lies in an accessible class

No bound on the degree of `w` is used here.
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W S : Finset α} {c : α → ℕ} {m k r p : ℕ}

/-- degree bound from the minimal cut -/
theorem Big.cut_bound (h : Big F W m k r p c) {P D : Finset ℕ} {U : ℕ}
    (hP : P ⊆ Acc F W c m r) (hU : U ∈ P) (hD : D ⊆ P) (hUD : U ∉ D) {z : α} (hz : z ∈ W)
    (hzD : c z ∈ D) (hDU : ∀ X ∈ P, X ≠ U → X ∉ D → ¬ Arc F W c (c z) X) :
    P.card + deg F (Bk W c (Acc F W c m r)) z ≤ D.card + 1 + deg F W z := by
  have h1 := h.lower ((sdiff_subset (t := insert U D)).trans hP) (y := z) (by
    intro j hj
    obtain ⟨hjA, hjn⟩ := mem_sdiff.1 hj
    rw [mem_insert, not_or] at hjn
    by_contra hcon'
    push Not at hcon'
    exact hDU j hjA hjn.1 hjn.2
      (arc_iff.2 ⟨fun e => hjn.2 (e ▸ hzD), z, mem_cls.2 ⟨hz, rfl⟩, hcon'⟩))
  rw [card_sdiff_of_subset (insert_subset hU hD), card_insert_of_notMem hUD] at h1
  have h3 := card_le_card (insert_subset hU hD)
  rw [card_insert_of_notMem hUD] at h3
  omega

/-- a vertex with two neighbours in one accessible class -/
theorem Big.lower2 (h : Big F W m k r p c) {y : α} (hy : y ∈ Bk W c (Acc F W c m r)) {j : ℕ}
    (hj : j ∈ Acc F W c m r) (h2 : 2 ≤ nb F W c y j) :
    (Acc F W c m r).card + 1 + deg F (Bk W c (Acc F W c m r)) y ≤ deg F W y := by
  rw [h.split y, ← add_sum_erase _ _ hj, ← card_erase_add_one hj]
  have : ((Acc F W c m r).erase j).card ≤ ∑ i ∈ (Acc F W c m r).erase j, nb F W c y i := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun i hi => nb_pos (h.nb_bk hy (mem_of_mem_erase hi))
  omega

/-- the tight case `q = 2`: three isolated vertices outside, all solo for `z` -/
theorem tight_two {B : Finset α} {z y1 y2 y3 : α} (hB : B.card = 2 * k + 1) (hk : 1 ≤ k)
    (hz : z ∉ B) (h1 : y1 ∈ B) (h2 : y2 ∈ B) (h3 : y3 ∈ B) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3)
    (h23 : y2 ≠ y3) (hdeg : ∀ y ∈ B, deg F B y ≤ 1)
    (i2 : ∀ v ∈ B, ¬ F.Adj y2 v) (i3 : ∀ v ∈ B, ¬ F.Adj y3 v)
    (hzn : ∀ v ∈ B, F.Adj z v → v = y1 ∨ v = y2 ∨ v = y3) :
    ∃ d, Over F (insert z (B.erase y1)) 2 k 0 d ∧ d y2 = 0 := by
  set Y0 := ((B.erase y1).erase y2).erase y3 with hY0
  have m2 : y2 ∈ B.erase y1 := mem_erase.2 ⟨h12.symm, h2⟩
  have m3 : y3 ∈ (B.erase y1).erase y2 := mem_erase.2 ⟨h23.symm, mem_erase.2 ⟨h13.symm, h3⟩⟩
  have hYB : Y0 ⊆ B := (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  obtain ⟨d0, hd0⟩ := hs_all α 2 F Y0 (k - 1)
    (by rw [hY0, card_erase_of_mem m3, card_erase_of_mem m2, card_erase_of_mem h1, hB]; omega)
    (fun v hv => by
      have : deg F Y0 v ≤ deg F B v := card_le_card (filter_subset_filter _ hYB)
      have := hdeg v (hYB hv)
      omega)
  have memY : ∀ v, v ∈ insert z (B.erase y1) ↔ v = z ∨ v = y2 ∨ v = y3 ∨ v ∈ Y0 := by
    intro v
    have e : v ∈ Y0 ↔ v ≠ y3 ∧ v ≠ y2 ∧ v ∈ B.erase y1 := by
      rw [hY0, mem_erase, mem_erase (a := v) (b := y2)]
    rw [mem_insert, e]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases a : v = y2
        · exact Or.inr (Or.inl a)
        by_cases b : v = y3
        · exact Or.inr (Or.inr (Or.inl b))
        · exact Or.inr (Or.inr (Or.inr ⟨b, a, h⟩))
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (h ▸ m2)
      · exact Or.inr (h ▸ mem_of_mem_erase m3)
      · exact Or.inr h.2.2
  have z2 : z ≠ y2 := fun e => hz (e ▸ h2)
  have z3 : z ≠ y3 := fun e => hz (e ▸ h3)
  have n2 : y2 ∉ Y0 := fun h => (mem_erase.1 (mem_of_mem_erase h)).1 rfl
  have n3 : y3 ∉ Y0 := notMem_erase _ _
  have nz : z ∉ Y0 := fun h => hz (hYB h)
  set d : α → ℕ := fun v => if v = z then 1 else if v = y2 ∨ v = y3 then 0 else d0 v with hd
  have dz : d z = 1 := by simp [hd]
  have d2 : d y2 = 0 := by simp [hd, z2.symm]
  have d3 : d y3 = 0 := by simp [hd, z3.symm]
  have d0' : ∀ v ∈ Y0, d v = d0 v := fun v hv => by
    have a : v ≠ z := fun e => nz (e ▸ hv)
    have b : v ≠ y2 := fun e => n2 (e ▸ hv)
    have c : v ≠ y3 := fun e => n3 (e ▸ hv)
    simp [hd, a, b, c]
  have half : ∀ a, a ∈ insert z (B.erase y1) → ∀ b, b ∈ insert z (B.erase y1) → F.Adj a b →
      (a = z ∨ a = y2 ∨ a = y3) → d a ≠ d b := by
    intro a ha b hb hab h
    rcases h with h | h | h
    · subst h
      rcases (memY b).1 hb with h' | h' | h' | h'
      · exact absurd h'.symm hab.ne
      · rw [dz, h', d2]; omega
      · rw [dz, h', d3]; omega
      · rcases hzn b (hYB h') hab with e | e | e
        · exact absurd e (mem_erase.1 (mem_of_mem_erase (mem_of_mem_erase h'))).1
        · exact absurd (e ▸ h') n2
        · exact absurd (e ▸ h') n3
    · subst h
      rcases mem_insert.1 hb with h' | h'
      · rw [d2, h', dz]; omega
      · exact absurd hab (i2 b (mem_of_mem_erase h'))
    · subst h
      rcases mem_insert.1 hb with h' | h'
      · rw [d3, h', dz]; omega
      · exact absurd hab (i3 b (mem_of_mem_erase h'))
  refine ⟨d, ⟨fun v hv => ?_, fun a ha b hb hab => ?_, by omega, fun n hn => ?_⟩, d2⟩
  · rcases (memY v).1 hv with h | h | h | h
    · rw [h, dz]; omega
    · rw [h, d2]; omega
    · rw [h, d3]; omega
    · rw [d0' v h]; exact hd0.1 v h
  · by_cases ha' : a = z ∨ a = y2 ∨ a = y3
    · exact half a ha b hb hab ha'
    by_cases hb' : b = z ∨ b = y2 ∨ b = y3
    · exact (half b hb a ha hab.symm hb').symm
    have a0 : a ∈ Y0 := by have := (memY a).1 ha; tauto
    have b0 : b ∈ Y0 := by have := (memY b).1 hb; tauto
    rw [d0' a a0, d0' b b0]
    exact hd0.2.1 a a0 b b0 hab
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · have : cls (insert z (B.erase y1)) d 0 = insert y2 (insert y3 (cls Y0 d0 0)) := by
        ext v
        rw [mem_cls, memY, mem_insert, mem_insert, mem_cls]
        constructor
        · rintro ⟨h | h | h | h, h'⟩
          · rw [h, dz] at h'; omega
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h, d0' v h ▸ h'⟩)
        · rintro (h | h | h)
          · exact ⟨Or.inr (Or.inl h), h ▸ d2⟩
          · exact ⟨Or.inr (Or.inr (Or.inl h)), h ▸ d3⟩
          · exact ⟨Or.inr (Or.inr (Or.inr h.1)), (d0' v h.1).trans h.2⟩
      rw [this, card_insert_of_notMem, card_insert_of_notMem (fun h => n3 (mem_cls.1 h).1),
        hd0.2.2 0 (by omega), if_pos rfl]
      · omega
      · rw [mem_insert, not_or]
        exact ⟨h23, fun h => n2 (mem_cls.1 h).1⟩
    · have : cls (insert z (B.erase y1)) d 1 = insert z (cls Y0 d0 1) := by
        ext v
        rw [mem_cls, memY, mem_insert, mem_cls]
        constructor
        · rintro ⟨h | h | h | h, h'⟩
          · exact Or.inl h
          · rw [h, d2] at h'; omega
          · rw [h, d3] at h'; omega
          · exact Or.inr ⟨h, d0' v h ▸ h'⟩
        · rintro (h | h)
          · exact ⟨Or.inl h, h ▸ dz⟩
          · exact ⟨Or.inr (Or.inr (Or.inr h.1)), (d0' v h.1).trans h.2⟩
      rw [this, card_insert_of_notMem (fun h => nz (mem_cls.1 h).1), hd0.2.2 1 (by omega),
        if_neg (by omega)]
      omega

theorem inside_aux {w : α} (hw : w ∈ W) (hwS : w ∉ S) (hno : ¬ ∃ c, Equit F W m k c)
    (hn : ∀ v ∈ W, v ∉ S → v ≠ w → deg F W v + 1 ≤ m) {N : ℕ} (hN : 3 ≤ N)
    (hmax : ∀ c, Stt F W m k r S c → c w ∈ Acc F W c m r → (Acc F W c m r).card ≤ N) :
    ∀ n, ∀ c, Stt F W m k r S c → c w ∈ Acc F W c m r → (Acc F W c m r).card = N →
      ∀ s, RA (Arc F W c) r s (c w) → s.card ≤ n → False := by
  intro n
  induction n with
  | zero =>
    intro c _ _ _ s hs hs0
    have := card_pos.2 ⟨_, hs.start_mem⟩
    omega
  | succ n ih =>
  intro c hst hwA hAN s hs hsn
  obtain ⟨p, hpr, h, hS⟩ := id hst
  obtain ⟨q, hq1, hq, hBk⟩ := h.card_bk hno
  have hcon := acc_conn (F := F) h.rm h.lt
  set A := Acc F W c m r with hA
  set B := Bk W c A with hB
  have hwr : c w ≠ r := fun e => hwS (hS ▸ mem_cls.2 ⟨hw, e⟩)
  have wmem : w ∈ cls W c (c w) := mem_cls.2 ⟨hw, rfl⟩
  have nrm : ∀ v ∈ W, c v ≠ r → v ≠ w → deg F W v + 1 ≤ m := fun v hv hvr hvw =>
    hn v hv (fun hvS => hvr (mem_cls.1 (hS.symm ▸ hvS : v ∈ cls W c r)).2) hvw
  have hBn : ∀ y ∈ B, deg F W y + 1 ≤ m := fun y hy =>
    nrm y (mem_bk.1 hy).1 (fun e => (mem_bk.1 hy).2 (e ▸ h.root_mem))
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
  -- a better colouring is impossible
  have noBetter : ∀ c' p', p' ≠ r → Big F W m k r p' c' → cls W c' r = cls W c r →
      A.card < (Acc F W c' m r).card → c' w ∈ Acc F W c' m r → False := by
    intro c' p' g1 g2 g3 g4 g5
    have := hmax c' ⟨p', g1, g2, g3.trans hS⟩ g5
    omega
  by_cases hc1 : Conn (Arc F W c) r (A.erase (c w))
  swap
  · -- some class needs the class of `w`
    obtain ⟨U, hU, D, hD, hDne, hUD, hwD, hDc, hDU⟩ :=
      min_cut hcon (c w) (cut_of_not_conn h.root_mem hwA hwr hc1)
    have hDn : ∀ z ∈ W, c z ∈ D → deg F W z + 1 ≤ m := fun z hz hzD =>
      nrm z hz (hDc _ hzD).1 fun e => hwD (e ▸ hzD)
    obtain ⟨c', p', g1, g2, g3, g4, g5⟩ := h.gen1 hno hq1 hq hBk hD hDne hDc hBn hDn
      (fun hlt z hz hzD => by
        have h1 := h.cut_bound (Subset.refl _) hU hD hUD hz hzD (hDU _ hzD)
        have := hDn z hz hzD
        rw [← hA, ← hB] at h1 ⊢
        omega)
    exact noBetter c' p' g1 g2 g3 g4 (g5 w hw hwA hwD)
  set P := A.erase (c w) with hP
  have hPA : P ⊆ A := erase_subset _ _
  have hPc : P.card + 1 = A.card := card_erase_add_one hwA
  obtain ⟨U, hU, D, hD, hDne, hUD, _, hDc, hDU⟩ := min_cut hc1 r (cut_root hc1 (by omega))
  have hDA : D ⊆ A := hD.trans hPA
  have hwD : c w ∉ D := fun h => (mem_erase.1 (hD h)).1 rfl
  have hDn : ∀ z ∈ W, c z ∈ D → deg F W z + 1 ≤ m := fun z hz hzD =>
    nrm z hz (hDc _ hzD).1 fun e => hwD (e ▸ hzD)
  have cutb : ∀ z ∈ W, c z ∈ D → deg F B z ≤ q + D.card + 1 := fun z hz hzD => by
    have h1 := h.cut_bound hPA hU hD hUD hz hzD (hDU _ hzD)
    have := hDn z hz hzD
    rw [← hA, ← hB] at h1
    omega
  have connA : ∀ i ∈ D, (∃ X ∈ P, X ≠ i ∧ Arc F W c (c w) X) →
      Conn (Arc F W c) r (A.erase i) := by
    rintro i hi ⟨X, hX, hXi, harc⟩
    have := conn_insert (hDc i hi).2 (mem_erase.2 ⟨hXi, hX⟩) harc
    have e : insert (c w) (P.erase i) = A.erase i := by
      have hne : c w ≠ i := fun e => hwD (e ▸ hi)
      rw [hP, erase_right_comm, insert_erase (mem_erase.2 ⟨hne, hwA⟩)]
    rwa [e] at this
  by_cases hfree : ∀ i ∈ D, ∃ X ∈ P, X ≠ i ∧ Arc F W c (c w) X
  · obtain ⟨c', p', g1, g2, g3, g4, g5⟩ := h.gen1 hno hq1 hq hBk hDA hDne
      (fun i hi => ⟨(hDc i hi).1, connA i hi (hfree i hi)⟩) hBn hDn
      (fun hlt z hz hzD => by have := cutb z hz hzD; rw [← hA, ← hB]; omega)
    exact noBetter c' p' g1 g2 g3 g4 (g5 w hw hwA hwD)
  -- the class of `w` has a single outlet `u0 ∈ D`
  push Not at hfree
  obtain ⟨u0, hu0, hout⟩ := hfree
  have hu0r := (hDc u0 hu0).1
  have hu0P := hD hu0
  have hu0A := hDA hu0
  have hwu0 : c w ≠ u0 := fun e => hwD (e ▸ hu0)
  have arcW : Arc F W c (c w) u0 := by
    obtain ⟨X, hX, hXa⟩ := exists_out hcon hwA hwr
    have hXP : X ∈ P := mem_erase.2 (mem_rem.1 hX).1
    by_contra hcon'
    exact hout X hXP (fun e => hcon' (e ▸ hXa)) hXa
  set P0 := P.erase u0 with hP0
  have hP0c : Conn (Arc F W c) r P0 := (hDc u0 hu0).2
  have hP0A : P0 ⊆ A := (erase_subset _ _).trans hPA
  have hu0P0 : u0 ∉ P0 := notMem_erase _ _
  have hwP0 : c w ∉ P0 := fun h => notMem_erase (c w) A (mem_of_mem_erase h)
  have hP0card : P0.card + 2 = A.card := by
    have := card_erase_add_one hu0P
    rw [← hP0] at this
    omega
  have hP0e : ∀ X ∈ A, X ≠ u0 → X = c w ∨ X ∈ P0 := fun X hX hXu => by
    by_cases e : X = c w
    · exact Or.inl e
    · exact Or.inr (mem_erase.2 ⟨hXu, mem_erase.2 ⟨e, hX⟩⟩)
  obtain ⟨X1, hX1, hX1a⟩ := exists_out hc1 hu0P hu0r
  have hX1 : X1 ∈ P0 := mem_erase.2 (mem_rem.1 hX1).1
  obtain ⟨_, v1, hv1, hv1n⟩ := arc_iff.1 hX1a
  have u0nrm : ∀ z ∈ cls W c u0, deg F W z + 1 ≤ m := fun z hz =>
    hDn z (mem_cls.1 hz).1 ((mem_cls.1 hz).2 ▸ hu0)
  have f1 : ∀ z ∈ cls W c u0, ∀ y ∈ B, SoloIn F (cls W c u0) z y →
      ∀ X ∈ P0, ∃ w ∈ cls W c X, F.Adj z w := fun z hz y hy hs X hX =>
    h.solo_nb hno hP0c hP0A hu0P0 hq hy (dagger y hy) hu0A hz hs.2 hX
  have nv1 : ∀ z, (∀ X ∈ P0, ∃ w ∈ cls W c X, F.Adj z w) → v1 ≠ z := fun z hz e => by
    obtain ⟨w, hw, hadj⟩ := hz X1 hX1
    exact hv1n w hw (e ▸ hadj)
  have f2 : ∀ v0 ∈ cls W c (c w), (∀ x ∈ cls W c u0, ¬ F.Adj v0 x) →
      ∀ z ∈ cls W c u0, ∀ y ∈ B, SoloIn F (cls W c u0) z y → ¬ F.Adj v0 y →
      ∃ x ∈ cls W c (c w), F.Adj z x := by
    intro v0 hv0 hv0n z hz y hy hs hvy
    by_contra hcon'
    push Not at hcon'
    obtain ⟨d, hd⟩ := dagger y hy
    obtain ⟨c', g1, g2, g3, g4⟩ := h.swapA hno hq hy hd hu0A hz hs.2 hwA hwu0 hcon'
    have same : ∀ j ∈ P0, cls W c' j = cls W c j := fun j hj =>
      g4 j (hP0A hj) (fun e => hu0P0 (e ▸ hj)) (fun e => hwP0 (e ▸ hj))
    have k1 := conn_insert (hP0c.congr_cls same) hX1 (i := u0)
      (arc_iff.2 ⟨fun e => hu0P0 (e ▸ hX1), v1, by
        rw [g2]; exact mem_insert_of_mem (mem_erase.2 ⟨nv1 z (f1 z hz y hy hs), hv1⟩), by
        rw [same X1 hX1]; exact hv1n⟩)
    have k2 := conn_insert k1 (mem_insert_self u0 P0) (i := c w)
      (arc_iff.2 ⟨hwu0, v0, by rw [g3]; exact mem_insert_of_mem hv0, by
        rw [g2]
        intro x hx
        rcases mem_insert.1 hx with e | hx
        · rw [e]; exact hvy
        · exact hv0n x (mem_of_mem_erase hx)⟩)
    exact hno (g1.finish (rtg_mono (fun _ _ h => h.1) (k2.2 _ (mem_insert_self _ _))))
  have nb2 : ∀ v0 ∈ cls W c (c w), (∀ x ∈ cls W c u0, ¬ F.Adj v0 x) →
      ∀ y ∈ B, F.Adj v0 y → 2 ≤ nb F W c y (c w) := by
    intro v0 hv0 hv0n y hy hvy
    by_contra hlt
    have hle : ((cls W c (c w)).filter (F.Adj y)).card ≤ 1 := by
      change nb F W c y (c w) ≤ 1; omega
    obtain ⟨x, hx, hadj⟩ := h.solo_nb hno hc1 hPA (notMem_erase _ _) hq hy (dagger y hy) hwA hv0
      (fun x hx hyx => card_le_one.1 hle x (mem_filter.2 ⟨hx, hyx⟩) v0
        (mem_filter.2 ⟨hv0, hvy.symm⟩)) hu0P
    exact hv0n x hx hadj
  have good : ∀ z ∈ cls W c u0, (∀ X ∈ P0, ∃ w ∈ cls W c X, F.Adj z w) →
      (∃ x ∈ cls W c (c w), F.Adj z x) → deg F B z ≤ q := fun z hz h1 h2 =>
    h.deg_le_of_all hq hu0A (u0nrm z hz) fun X hX => by
      obtain ⟨hXu, hX⟩ := mem_erase.1 hX
      rcases hP0e X hX hXu with e | e
      · rw [e]; exact h2
      · exact h1 X e
  by_cases hbig : 2 ≤ D.card ∨ q ≤ 1
  · -- enough removable classes
    obtain ⟨_, v0, hv0, hv0n⟩ := arc_iff.1 arcW
    have connD : ∀ i ∈ D, i ≠ u0 → Conn (Arc F W c) r (A.erase i) := fun i hi hiu =>
      connA i hi ⟨u0, hu0P, hiu.symm, arcW⟩
    have hqD : q ≤ D.card := by
      by_contra hlt
      have h2 : 2 ≤ D.card := by have := card_pos.2 hDne; omega
      obtain ⟨i, hi, hiu⟩ := exists_mem_ne h2 u0
      refine h.half_class hno hq1 hBk (hDA hi) (hDc i hi).1 w
        (fun z hz y hy _ hs => ?_) fun z hz => ?_
      · obtain ⟨hzW, hcz⟩ := mem_cls.1 hz
        exact h.deg_le_of_all hq (hDA hi) (hDn z hzW (hcz ▸ hi))
          (h.solo_all hno hq (hDA hi) (connD i hi hiu) hz hy hs (dagger y hy))
      · obtain ⟨hzW, hcz⟩ := mem_cls.1 hz
        have := cutb z hzW (hcz ▸ hi)
        rw [← hA, ← hB]
        omega
    obtain ⟨G, hG⟩ : ∃ G : α → α → Prop, ∀ z y,
        G z y ↔ (Sol F W c z y ∧ ¬ (c z = u0 ∧ F.Adj v0 y)) := ⟨_, fun _ _ => Iff.rfl⟩
    obtain ⟨z, hz, y1, hy1, y2, hy2, hs1, hs2, h12, hnadj⟩ :
        ∃ z ∈ W.filter (fun z => c z ∈ D), ∃ y1 ∈ B, ∃ y2 ∈ B,
          G z y1 ∧ G z y2 ∧ y1 ≠ y2 ∧ ¬ F.Adj y1 y2 := by
      by_contra hcl
      push Not at hcl
      have := (clique_count (F := F) (B := B) (B0 := B) (Z := W.filter (fun z => c z ∈ D))
        (G := G) (Subset.refl _) hqD hq1
        hBdeg (fun y hy => by
          by_cases hvy : F.Adj v0 y
          · have h1 := h.solo_lower (x := 1) hq ((erase_subset u0 D).trans hDA) hy (hBn y hy)
              (Or.inr ⟨c w, hwA, fun h => hwD (mem_of_mem_erase h), nb2 v0 hv0 hv0n y hy hvy⟩)
            have h2 : (W.filter fun z => c z ∈ D.erase u0 ∧ Sol F W c z y).card ≤
                ((W.filter (fun z => c z ∈ D)).filter
                  fun z => G z y).card :=
              card_le_card fun z hz => by
                obtain ⟨a1, a2, a3⟩ := mem_filter.1 hz
                obtain ⟨a4, a5⟩ := mem_erase.1 a2
                exact mem_filter.2 ⟨mem_filter.2 ⟨a1, a5⟩, (hG _ _).2 ⟨a3, fun h => a4 h.1⟩⟩
            rw [← hA, ← hB, card_erase_of_mem hu0] at h1
            have := card_pos.2 hDne
            omega
          · have h1 := h.solo_lower (x := 0) hq hDA hy (hBn y hy) (Or.inl rfl)
            have h2 : (W.filter fun z => c z ∈ D ∧ Sol F W c z y).card ≤
                ((W.filter (fun z => c z ∈ D)).filter
                  fun z => G z y).card :=
              card_le_card fun z hz => by
                obtain ⟨a1, a2, a3⟩ := mem_filter.1 hz
                exact mem_filter.2 ⟨mem_filter.2 ⟨a1, a2⟩, (hG _ _).2 ⟨a3, fun h => hvy h.2⟩⟩
            rw [← hA, ← hB] at h1
            omega)
        (fun z hz y1 hy1 y2 hy2 g1 g2 => hcl z hz y1 hy1 y2 hy2 g1 g2)).1
      rw [h.card_classes hno hDA fun i hi => (hDc i hi).1, hBk] at this
      have e : (q * k + 1) * D.card = D.card * k * q + D.card := by ring
      have := card_pos.2 hDne
      omega
    rw [hG] at hs1 hs2
    obtain ⟨hzW, hzD⟩ := mem_filter.1 hz
    have hzc : z ∈ cls W c (c z) := mem_cls.2 ⟨hzW, rfl⟩
    by_cases hzu : c z = u0
    · have hzu' : z ∈ cls W c u0 := hzu ▸ hzc
      have s1 : SoloIn F (cls W c u0) z y1 := hzu ▸ hs1.1
      have s2 : SoloIn F (cls W c u0) z y2 := hzu ▸ hs2.1
      have n1 : ¬ F.Adj v0 y1 := fun h => hs1.2 ⟨hzu, h⟩
      have a1 := f1 z hzu' y1 hy1 s1
      obtain ⟨c', p', g1, g2, g3, g4, g5, g6⟩ := h.gain hno hq hu0A hu0r hP0c hP0A hu0P0 hzu'
        (good z hzu' a1 (f2 v0 hv0 hv0n z hzu' y1 hy1 s1 n1)) hy1 hy2 s1 s2 h12 hnadj
        (dagger y1 hy1) hX1 hv1 (nv1 z a1) hv1n
      have hcw : cls W c' (c w) = cls W c (c w) := g4 _ hwA hwu0
      have hwA' : c w ∈ Acc F W c' m r := acc_closed g2.lt
        (g6 (mem_insert_of_mem (mem_insert_self _ _)))
        (arc_iff.2 ⟨hwu0, v0, by rw [hcw]; exact hv0, by
          rw [g3]
          intro x hx
          rcases mem_insert.1 hx with e | hx
          · rw [e]; exact n1
          · exact hv0n x (mem_of_mem_erase hx)⟩)
      have hsub : insert (c' y2) A ⊆ Acc F W c' m r := by
        intro j hj
        rcases mem_insert.1 hj with e | hj
        · rw [e]; exact g6 (mem_insert_self _ _)
        by_cases hju : j = u0
        · rw [hju]; exact g6 (mem_insert_of_mem (mem_insert_self _ _))
        rcases hP0e j hj hju with e | e
        · rw [e]; exact hwA'
        · exact g6 (mem_insert_of_mem (mem_insert_of_mem e))
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem g5] at hcard
      have hw' : w ∈ cls W c' (c w) := by rw [hcw]; exact wmem
      exact noBetter c' p' g1 g2 (g4 r h.root_mem hu0r.symm)
        (lt_of_lt_of_le (Nat.lt_succ_self _) hcard)
        (by rw [(mem_cls.1 hw').2]; exact hwA')
    · obtain ⟨c', p', g1, g2, g3, g4, g5⟩ := h.gain_all hno hq (hDA hzD) (hDc _ hzD).1
        (connD _ hzD hzu) hzc (hDn z hzW hzD) hy1 hy2 hs1.1 hs2.1 h12 hnadj (dagger y1 hy1)
      exact noBetter c' p' g1 g2 g3 g4 (g5 w hw hwA fun e => hwD (e ▸ hzD))
  -- now `D = {u0}` and `q ≥ 2`
  push Not at hbig
  obtain ⟨hD1, hq2⟩ := hbig
  have hD1' : D.card = 1 := by have := card_pos.2 hDne; omega
  have b2 : ∀ z ∈ cls W c u0, deg F B z ≤ q + 2 := fun z hz => by
    have := cutb z (mem_cls.1 hz).1 ((mem_cls.1 hz).2 ▸ hu0)
    omega
  have b1 : ∀ z ∈ W, deg F W z + 1 ≤ m → (∀ X ∈ P0, ∃ w ∈ cls W c X, F.Adj z w) →
      deg F B z ≤ q + 1 := fun z _ hz h1 => by
    have := h.lower hP0A h1
    rw [← hA, ← hB] at this
    omega
  by_cases hv : ∃ v0 ∈ cls W c (c w), v0 ≠ w ∧ ∀ x ∈ cls W c u0, ¬ F.Adj v0 x
  · -- a normal witness from the class of `w`
    obtain ⟨v0, hv0, hv0w, hv0n⟩ := hv
    have hv0W := (mem_cls.1 hv0).1
    have dv0 : deg F B v0 ≤ q + 1 := by
      refine b1 v0 hv0W (nrm v0 hv0W (by rw [(mem_cls.1 hv0).2]; exact hwr) hv0w) fun X hX => ?_
      by_contra hcon'
      push Not at hcon'
      exact hout X (mem_of_mem_erase hX) (mem_erase.1 hX).1
        (arc_iff.2 ⟨fun e => hwP0 (e ▸ hX), v0, hv0, hcon'⟩)
    obtain ⟨Nv, hNv⟩ : ∃ Nv : α → Prop, ∀ y, ¬ Nv y := ⟨fun _ => False, fun _ h => h⟩
    set sl : α → Finset α := fun z =>
      B.filter fun y => SoloIn F (cls W c u0) z y ∧ ¬ Nv y with hsl
    have msl : ∀ z y, y ∈ sl z ↔ y ∈ B ∧ SoloIn F (cls W c u0) z y := fun z y => by
      rw [hsl, mem_filter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hNv y⟩⟩
    have hcount := half_count (F := F) (B := B) (V := cls W c u0) Nv
      (fun y hy => h.nb_bk hy hu0A)
    have e0 : (B.filter Nv).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun y _ => hNv y
    rw [e0, add_zero, hBk] at hcount
    change 2 * (q * k + 1) ≤ ∑ z ∈ cls W c u0, (deg F B z + (sl z).card) at hcount
    have slsub : ∀ z, sl z ⊆ B.filter (F.Adj z) := fun z y hy => by
      obtain ⟨h1, h2⟩ := (msl z y).1 hy
      exact mem_filter.2 ⟨h1, h2.1.symm⟩
    have sldeg : ∀ z, (sl z).card ≤ deg F B z := fun z => card_le_card (slsub z)
    have alt : ∀ z ∈ cls W c u0, deg F B z + (sl z).card ≤ 2 * q ∨
        (deg F B z ≤ q + 1 ∧ q ≤ (sl z).card ∧ (∀ y ∈ sl z, F.Adj v0 y) ∧
          ∀ X ∈ P0, ∃ w ∈ cls W c X, F.Adj z w) := by
      intro z hz
      rcases (sl z).eq_empty_or_nonempty with he | ⟨y, hy⟩
      · left; rw [he, card_empty]; have := b2 z hz; omega
      obtain ⟨hyB, hys⟩ := (msl z y).1 hy
      have a1 := f1 z hz y hyB hys
      have a2 := b1 z (mem_cls.1 hz).1 (u0nrm z hz) a1
      have a3 := sldeg z
      by_cases hall : ∀ y ∈ sl z, F.Adj v0 y
      · by_cases hq' : q ≤ (sl z).card
        · exact Or.inr ⟨a2, hq', hall, a1⟩
        · left; omega
      · push Not at hall
        obtain ⟨y', hy', hn'⟩ := hall
        obtain ⟨hyB', hys'⟩ := (msl z y').1 hy'
        have := good z hz a1 (f2 v0 hv0 hv0n z hz y' hyB' hys' hn')
        left; omega
    have hk : (cls W c u0).card = k := h.card_acc' hno hu0A hu0r
    obtain ⟨z1, hz1, hz1big⟩ : ∃ z ∈ cls W c u0, 2 * q < deg F B z + (sl z).card := by
      by_contra hcon'
      push Not at hcon'
      have := sum_le_sum hcon'
      rw [sum_const, smul_eq_mul, hk] at this
      have e : k * (2 * q) = 2 * (q * k) := by ring
      omega
    obtain ⟨d1, d2, d3, d4⟩ := (alt z1 hz1).resolve_left (by omega)
    have hv1z : v1 ≠ z1 := nv1 z1 d4
    have others : ∀ z ∈ (cls W c u0).erase z1, deg F B z + (sl z).card ≤ 2 * q := by
      intro z hz
      obtain ⟨hzz, hz⟩ := mem_erase.1 hz
      refine (alt z hz).resolve_right fun ⟨_, e2, e3, _⟩ => ?_
      have hdis : Disjoint (sl z1) (sl z) := disjoint_left.2 fun y h1 h2 =>
        hzz (((msl z1 y).1 h1).2.2 z hz ((msl z y).1 h2).2.1)
      have hsub : sl z1 ∪ sl z ⊆ B.filter (F.Adj v0) := fun y hy => by
        rcases mem_union.1 hy with h1 | h1
        · exact mem_filter.2 ⟨((msl z1 y).1 h1).1, d3 y h1⟩
        · exact mem_filter.2 ⟨((msl z y).1 h1).1, e3 y h1⟩
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hdis] at h1
      change _ ≤ deg F B v0 at h1
      omega
    have hv1e : v1 ∈ (cls W c u0).erase z1 := mem_erase.2 ⟨hv1z, hv1⟩
    have v1val : deg F B v1 + (sl v1).card ≤ q + 2 := by
      have : sl v1 = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨h1, h2⟩ := (msl v1 y).1 hy
        exact nv1 v1 (f1 v1 hv1 y h1 h2) rfl
      rw [this, card_empty]
      exact b2 v1 hv1
    rw [← add_sum_erase _ _ hz1, ← add_sum_erase _ _ hv1e] at hcount
    have hrest : ∑ z ∈ ((cls W c u0).erase z1).erase v1, (deg F B z + (sl z).card)
        ≤ (k - 2) * (2 * q) := by
      refine (sum_le_sum fun z hz => others z (mem_of_mem_erase hz)).trans ?_
      rw [sum_const, smul_eq_mul, card_erase_of_mem hv1e, card_erase_of_mem hz1, hk]
      exact le_of_eq (by rw [Nat.sub_sub])
    have hk2 : 2 ≤ k := by
      have := card_pos.2 ⟨v1, hv1e⟩
      rw [card_erase_of_mem hz1, hk] at this
      omega
    have hq2' : q = 2 ∧ (sl z1).card = q + 1 ∧ deg F B z1 = q + 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [Nat.add_sub_cancel] at hrest
      have e1 : 2 * (q * (k' + 2) + 1) = 2 * (k' * q) + 4 * q + 2 := by ring
      have e2 : k' * (2 * q) = 2 * (k' * q) := by ring
      have := sldeg z1
      have := others v1 hv1e
      omega
    obtain ⟨hq2e, hsl3, hdz⟩ := hq2'
    -- the tight case
    have sleq : sl z1 = B.filter (F.Adj z1) :=
      eq_of_subset_of_card_le (slsub z1) (by rw [hsl3, ← hdz]; exact le_rfl)
    rw [hq2e] at hsl3
    obtain ⟨y1, y2, y3, h12, h13, h23, hset⟩ := card_eq_three.1 hsl3
    have mem3 : ∀ y, y ∈ sl z1 ↔ y = y1 ∨ y = y2 ∨ y = y3 := fun y => by rw [hset]; simp
    have hy1 := (mem3 y1).2 (Or.inl rfl)
    have hy2 := (mem3 y2).2 (Or.inr (Or.inl rfl))
    have hy3 := (mem3 y3).2 (Or.inr (Or.inr rfl))
    obtain ⟨hy1B, hs1⟩ := (msl z1 y1).1 hy1
    obtain ⟨hy2B, hs2⟩ := (msl z1 y2).1 hy2
    obtain ⟨hy3B, hs3⟩ := (msl z1 y3).1 hy3
    have iso : ∀ y ∈ sl z1, ∀ v ∈ B, ¬ F.Adj y v := by
      intro y hy v hv hadj
      have hyB := ((msl z1 y).1 hy).1
      have a1 := h.lower2 hyB hwA (nb2 v0 hv0 hv0n y hyB (d3 y hy))
      have a2 := hBn y hyB
      have a3 : 0 < deg F B y := card_pos.2 ⟨v, mem_filter.2 ⟨hv, hadj⟩⟩
      rw [← hA, ← hB] at a1
      omega
    have hz1B : z1 ∉ B := h.not_bk hu0A hz1
    obtain ⟨d, hd, hdy2⟩ := tight_two (F := F) (k := k) (by rw [hBk, hq2e]) (by omega) hz1B hy1B
      hy2B hy3B h12 h13 h23 (fun y hy => by have := hBdeg y hy; omega) (iso y2 hy2) (iso y3 hy3)
      (fun v hv hadj => (mem3 v).1 (by rw [sleq]; exact mem_filter.2 ⟨hv, hadj⟩))
    rw [← hq2e] at hd
    have hy1u : y1 ∉ cls W c u0 := fun h' => h.not_bk hu0A h' hy1B
    have I0ind : ∀ a ∈ insert y1 ((cls W c u0).erase z1),
        ∀ b ∈ insert y1 ((cls W c u0).erase z1), ¬ F.Adj a b := by
      have yy : ∀ b ∈ (cls W c u0).erase z1, ¬ F.Adj y1 b := fun b hb hadj =>
        (mem_erase.1 hb).1 (hs1.2 b (mem_erase.1 hb).2 hadj)
      intro a ha b hb hab
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact hab.ne (ha'.trans hb'.symm)
      · exact yy b hb' (ha' ▸ hab)
      · exact yy a ha' (hb' ▸ hab.symm)
      · exact h.indep a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
    have hy2Y : y2 ∈ insert z1 (B.erase y1) := mem_insert_of_mem (mem_erase.2 ⟨h12.symm, hy2B⟩)
    obtain ⟨c', p', g1, g2, g3, g4, g5, g6⟩ := h.replace hno
      (I0 := insert y1 ((cls W c u0).erase z1)) (Y := insert z1 (B.erase y1)) hq hu0A hu0r
      (by
        intro v
        rw [mem_insert, mem_insert, mem_erase, mem_erase]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inr (h ▸ hy1B)
          · exact Or.inl h.2
          · exact Or.inl (h ▸ hz1)
          · exact Or.inr h.2
        · rintro (h | h)
          · by_cases hvz : v = z1
            · exact Or.inr (Or.inl hvz)
            · exact Or.inl (Or.inr ⟨hvz, h⟩)
          · by_cases hvy : v = y1
            · exact Or.inl (Or.inl hvy)
            · exact Or.inr (Or.inr ⟨hvy, h⟩))
      (by
        intro v hv hv'
        rcases mem_insert.1 hv with h1 | h1 <;> rcases mem_insert.1 hv' with h2 | h2
        · exact hz1B ((h1.symm.trans h2) ▸ hy1B)
        · exact (mem_erase.1 h2).1 h1
        · exact (mem_erase.1 h1).1 h2
        · exact h.not_bk hu0A (mem_of_mem_erase h1) (mem_of_mem_erase h2))
      I0ind
      (by rw [card_insert_of_notMem (fun h => hy1u (mem_of_mem_erase h)),
        card_erase_add_one hz1, hk]) hd
    have := (replace_gain hu0A
      (insert_subset (mem_cls.1 hz1).1 ((erase_subset _ _).trans h.bk_subset))
      g2 g3 g4 g5 hP0c hP0A hu0P0 hX1 (mem_insert_of_mem (mem_erase.2 ⟨hv1z, hv1⟩)) hv1n hy2Y
      (by
        intro x hx hadj
        rcases mem_insert.1 hx with h1 | h1
        · exact iso y2 hy2 y1 hy1B (h1 ▸ hadj)
        · exact (mem_erase.1 h1).1 (hs2.2 x (mem_erase.1 h1).2 hadj))).1
    have hp' : p' ∈ Acc F W c' m r := by
      rw [← g6 y2 hy2Y hdy2]; exact this (mem_insert_self _ _)
    exact g2.p_notMem hno hp'
  -- only `w` itself leads from its class to `u0`
  push Not at hv
  have hwn : ∀ x ∈ cls W c u0, ¬ F.Adj w x := by
    obtain ⟨_, v0, hv0, hv0n⟩ := arc_iff.1 arcW
    by_cases e : v0 = w
    · exact e ▸ hv0n
    · obtain ⟨x, hx, hadj⟩ := hv v0 hv0 e
      exact absurd hadj (hv0n x hx)
  by_cases hbad : ∃ z ∈ cls W c u0, (∀ X ∈ P0, ∃ w ∈ cls W c X, F.Adj z w) ∧
      ∀ x ∈ cls W c (c w), ¬ F.Adj z x
  swap
  · refine h.half_class hno hq1 hBk hu0A hu0r w (fun z hz y hy _ hs => ?_) fun z hz => ?_
    · have a1 := f1 z hz y hy hs
      refine good z hz a1 ?_
      by_contra hcon'
      push Not at hcon'
      exact hbad ⟨z, hz, a1, hcon'⟩
    · have := b2 z hz
      rw [← hA, ← hB]
      omega
  -- swap `w` and `z`: the class of `w` moves towards the root
  obtain ⟨z, hz, hz1, hz2⟩ := hbad
  obtain ⟨hzW, hzc⟩ := mem_cls.1 hz
  have hzw : z ≠ w := fun e => hwu0 (by rw [← e]; exact hzc)
  set c' : α → ℕ := fun v => if v = z then c w else if v = w then u0 else c v with hc'
  have c'z : c' z = c w := if_pos rfl
  have c'w : c' w = u0 := by simp [hc', hzw.symm]
  have c'o : ∀ v, v ≠ z → v ≠ w → c' v = c v := fun v h1 h2 => by simp [hc', h1, h2]
  have clsu : cls W c' u0 = insert w ((cls W c u0).erase z) := by
    ext v
    rw [mem_insert, mem_erase, mem_cls, mem_cls]
    by_cases h1 : v = z
    · rw [h1, c'z]
      exact ⟨fun h => absurd h.2 hwu0, fun h => h.elim (fun h => absurd h hzw) fun h =>
        absurd rfl h.1⟩
    by_cases h2 : v = w
    · rw [h2, c'w]; simp [hw]
    · rw [c'o v h1 h2]; simp [h1, h2]
  have clsw : cls W c' (c w) = insert z ((cls W c (c w)).erase w) := by
    ext v
    rw [mem_insert, mem_erase, mem_cls, mem_cls]
    by_cases h1 : v = z
    · rw [h1, c'z]; simp [hzW]
    by_cases h2 : v = w
    · rw [h2, c'w]
      exact ⟨fun h => absurd h.2.symm hwu0, fun h => h.elim (fun h => absurd h hzw.symm) fun h =>
        absurd rfl h.1⟩
    · rw [c'o v h1 h2]; simp [h1, h2]
  have clso : ∀ j, j ≠ u0 → j ≠ c w → cls W c' j = cls W c j := by
    intro j hj1 hj2
    ext v
    rw [mem_cls, mem_cls]
    by_cases h1 : v = z
    · rw [h1, c'z, hzc]
      exact ⟨fun h => absurd h.2.symm hj2, fun h => absurd h.2.symm hj1⟩
    by_cases h2 : v = w
    · rw [h2, c'w]
      exact ⟨fun h => absurd h.2.symm hj1, fun h => absurd h.2.symm hj2⟩
    · rw [c'o v h1 h2]
  have hwnu : w ∉ (cls W c u0).erase z := fun h =>
    hwu0 (mem_cls.1 (mem_of_mem_erase h)).2
  have hznw : z ∉ (cls W c (c w)).erase w := fun h =>
    hwu0 ((mem_cls.1 (mem_of_mem_erase h)).2.symm.trans hzc)
  have hbig' : Big F W m k r p c' := by
    refine ⟨fun v hv => ?_, fun a ha b hb hab heq => ?_, h.rm, h.pm, fun i hi => ?_⟩
    · by_cases h1 : v = z
      · rw [h1, c'z]; exact h.lt w hw
      by_cases h2 : v = w
      · rw [h2, c'w]; exact mem_range.1 (acc_subset hu0A)
      · rw [c'o v h1 h2]; exact h.lt v hv
    · have ha' : a ∈ cls W c' (c' a) := mem_cls.2 ⟨ha, rfl⟩
      have hb' : b ∈ cls W c' (c' a) := mem_cls.2 ⟨hb, heq.symm⟩
      by_cases h1 : c' a = u0
      · rw [h1, clsu] at ha' hb'
        rcases mem_insert.1 ha' with e | e <;> rcases mem_insert.1 hb' with e' | e'
        · exact hab.ne (e.trans e'.symm)
        · exact hwn b (mem_of_mem_erase e') (e ▸ hab)
        · exact hwn a (mem_of_mem_erase e) (e' ▸ hab.symm)
        · exact h.indep a (mem_of_mem_erase e) b (mem_of_mem_erase e') hab
      by_cases h2 : c' a = c w
      · rw [h2, clsw] at ha' hb'
        rcases mem_insert.1 ha' with e | e <;> rcases mem_insert.1 hb' with e' | e'
        · exact hab.ne (e.trans e'.symm)
        · exact hz2 b (mem_of_mem_erase e') (e ▸ hab)
        · exact hz2 a (mem_of_mem_erase e) (e' ▸ hab.symm)
        · exact h.indep a (mem_of_mem_erase e) b (mem_of_mem_erase e') hab
      · rw [clso _ h1 h2] at ha' hb'
        exact h.indep a ha' b hb' hab
    · rw [← h.card i hi]
      congr 1
      by_cases h1 : i = u0
      · rw [h1, clsu, card_insert_of_notMem hwnu, card_erase_add_one hz]
      by_cases h2 : i = c w
      · rw [h2, clsw, card_insert_of_notMem hznw, card_erase_add_one wmem]
      · rw [clso i h1 h2]
  have hst' : Stt F W m k r S c' :=
    ⟨p, hpr, hbig', by rw [clso r hu0r.symm hwr.symm, hS]⟩
  have same : ∀ j ∈ P0, cls W c' j = cls W c j := fun j hj =>
    clso j (fun e => hu0P0 (e ▸ hj)) (fun e => hwP0 (e ▸ hj))
  have k1 := conn_insert (hP0c.congr_cls same) hX1 (i := u0)
    (arc_iff.2 ⟨fun e => hu0P0 (e ▸ hX1), v1, by
      rw [clsu]; exact mem_insert_of_mem (mem_erase.2 ⟨nv1 z hz1, hv1⟩), by
      rw [same X1 hX1]; exact hv1n⟩)
  have k2 := conn_insert k1 (mem_insert_self u0 P0) (i := c w)
    (arc_iff.2 ⟨hwu0, z, by rw [clsw]; exact mem_insert_self _ _, by
      rw [clsu]
      intro x hx
      rcases mem_insert.1 hx with e | hx
      · rw [e]; exact hz2 w wmem
      · exact h.indep z hz x (mem_of_mem_erase hx)⟩)
  have hAe : insert (c w) (insert u0 P0) = A := by
    rw [hP0, insert_erase hu0P, hP, insert_erase hwA]
  rw [hAe] at k2
  have hAsub : A ⊆ Acc F W c' m r := conn_subset_acc acc_subset k2
  have hw' : c' w ∈ Acc F W c' m r := by rw [c'w]; exact hAsub hu0A
  have hcard' : (Acc F W c' m r).card = N :=
    le_antisymm (hmax c' hst' hw') (hAN ▸ card_le_card hAsub)
  -- the path from the new class of `w` is shorter
  have mA : ∀ x, ReflTransGen (Arc F W c) x r → x ∈ A := by
    intro x hx
    rcases ReflTransGen.cases_head hx with e | ⟨j, ⟨_, u, hu, hc, _⟩, _⟩
    · rw [e]; exact h.root_mem
    · exact mem_filter.2 ⟨mem_range.2 (hc ▸ h.lt u hu), hx⟩
  generalize hcw : c w = cw at hs
  cases hs with
  | root => exact hwr hcw
  | @step s' _ j hij hns h' =>
    subst hcw
    have hj : j = u0 := by
      by_contra hne
      exact hout j (mem_erase.2 ⟨hij.1.symm, mA j (h'.reach j h'.start_mem)⟩) hne hij
    subst hj
    refine ih c' hst' hw' hcard' s' (c'w ▸ h'.congr fun a ha b hb hbj hab => ?_) ?_
    · have hacw : a ≠ c w := fun e => hns (e ▸ ha)
      have hbcw : b ≠ c w := fun e => hns (e ▸ hb)
      have hbP0 : b ∈ P0 := (hP0e b (mA b (h'.reach b hb)) hbj).resolve_left hbcw
      by_cases haj : a = j
      · subst haj
        obtain ⟨e1, v, hv', hvn⟩ := arc_iff.1 hab
        refine arc_iff.2 ⟨e1, v, ?_, by rw [same b hbP0]; exact hvn⟩
        rw [clsu]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e => ?_, hv'⟩)
        obtain ⟨x, hx, hadj⟩ := hz1 b hbP0
        exact hvn x hx (e ▸ hadj)
      · exact arc_of_cls (clso a haj hacw).ge (same b hbP0).le hab
    · rw [card_insert_of_notMem hns] at hsn
      omega

/-- **Theorem E.** Let `S` be the root and let every vertex outside `S` other than `w` have degree
at most `m - 1` (no condition on `w`). If some rooted colouring with root `S` has the class of `w`
accessible and at least three accessible classes, there is an equitable colouring. -/
theorem inside {w : α} (hw : w ∈ W) (hwS : w ∉ S)
    (hn : ∀ v ∈ W, v ∉ S → v ≠ w → deg F W v + 1 ≤ m)
    (hst : ∃ c, Stt F W m k r S c ∧ c w ∈ Acc F W c m r ∧ 3 ≤ (Acc F W c m r).card) :
    ∃ c, Equit F W m k c := by
  by_contra hno
  obtain ⟨c0, h1, h2, h3⟩ := hst
  obtain ⟨c, ⟨g1, g2⟩, hmax⟩ := exists_max
    (Q := fun c => Stt F W m k r S c ∧ c w ∈ Acc F W c m r)
    (fun c => (Acc F W c m r).card) m acc_card_le ⟨c0, h1, h2⟩
  obtain ⟨p, _, hB, _⟩ := id g1
  obtain ⟨s, hs⟩ := RA.of_reach (mem_filter.1 g2).2
  exact inside_aux hw hwS hno hn (h3.trans (hmax c0 ⟨h1, h2⟩)) (fun c' a b => hmax c' ⟨a, b⟩)
    s.card c g1 g2 rfl s hs le_rfl

end CliqueFactors

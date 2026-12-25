import CliqueFactors.Two.Outside

/-!
# The cases `m = 2` and `m = 3` of the conjecture, for every `r`
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W S : Finset α} {c : α → ℕ} {m k r p : ℕ}

/-- with one colour outside the accessible part, that part is independent -/
theorem Big.bk_indep (h : Big F W m k r p c) (hq : 1 + (Acc F W c m r).card = m) :
    ∀ a ∈ Bk W c (Acc F W c m r), ∀ b ∈ Bk W c (Acc F W c m r), ¬ F.Adj a b := by
  intro a ha b hb hab
  have h1 : (range m \ Acc F W c m r).card ≤ 1 := by
    rw [card_sdiff_of_subset acc_subset, card_range]; omega
  have mem : ∀ v ∈ Bk W c (Acc F W c m r), c v ∈ range m \ Acc F W c m r := fun v hv =>
    mem_sdiff.2 ⟨mem_range.2 (h.lt v (mem_bk.1 hv).1), (mem_bk.1 hv).2⟩
  exact h.prop a (mem_bk.1 ha).1 b (mem_bk.1 hb).1 hab (card_le_one.1 h1 _ (mem a ha) _ (mem b hb))

theorem equit_one {Y : Finset α} (hY : Y.card = k) (hi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ F.Adj a b) :
    Equit F Y 1 k fun _ => 0 := by
  refine ⟨fun _ _ => Nat.zero_lt_one, fun a ha b hb hab => absurd hab (hi a ha b hb), fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  rw [← hY]
  congr 1
  ext v
  rw [mem_cls]
  simp

/-- **`m = 3`, main step.** -/
theorem main3 {w1 w2 : α} (hw12 : w1 ≠ w2)
    (hn : ∀ v ∈ W, v ∉ S → v ≠ w1 → v ≠ w2 → deg F W v ≤ 2)
    (h1 : deg F W w1 ≤ 3) (h2 : deg F W w2 ≤ 3)
    (hst : ∃ c, Stt F W 3 k r S c)
    (hy0 : ∃ y ∈ W, y ∉ S ∧ ∀ s ∈ S, ¬ F.Adj y s) : ∃ c, Equit F W 3 k c := by
  by_contra hno
  obtain ⟨c, p, hpr, h, hS⟩ := hst
  obtain ⟨y0, hy0W, hy0S, hy0n⟩ := hy0
  have ha2 : 2 ≤ (Acc F W c 3 r).card := two_le_acc h hy0W (hS ▸ hy0S) (hS ▸ hy0n)
  obtain ⟨q, hq1, hq, hBk⟩ := h.card_bk hno
  obtain rfl : q = 1 := by omega
  have hcon := acc_conn (F := F) h.rm h.lt
  have hBi := h.bk_indep hq
  set A := Acc F W c 3 r with hA
  set B := Bk W c A with hB
  have hrA : r ∈ A := h.root_mem
  obtain ⟨i, hi, hir⟩ := exists_mem_ne (s := A) (by omega) r
  have hAe : A.erase i = {r} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_erase.2 ⟨hir.symm, hrA⟩)) ?_).symm
    rw [card_erase_of_mem hi, card_singleton]; omega
  have hPc : Conn (Arc F W c) r {r} :=
    ⟨mem_singleton_self _, fun x hx => by rw [mem_singleton.1 hx]⟩
  have hPA : ({r} : Finset ℕ) ⊆ A := singleton_subset_iff.2 hrA
  have hiP : i ∉ ({r} : Finset ℕ) := fun h => hir (mem_singleton.1 h)
  have nrm : ∀ v ∈ W, c v ≠ r → v ≠ w1 → v ≠ w2 → deg F W v ≤ 2 := fun v hv hvr =>
    hn v hv (fun hvS => hvr (mem_cls.1 (hS.symm ▸ hvS : v ∈ cls W c r)).2)
  have d3 : ∀ v ∈ W, c v ≠ r → deg F W v ≤ 3 := fun v hv hvr => by
    by_cases e1 : v = w1
    · rw [e1]; exact h1
    by_cases e2 : v = w2
    · rw [e2]; exact h2
    · exact (nrm v hv hvr e1 e2).trans (by omega)
  have dagger : ∀ y ∈ B, ∃ d, Equit F (B.erase y) 1 k d := fun y hy =>
    ⟨_, equit_one (by rw [card_erase_of_mem hy, hBk]; omega)
      fun a ha b hb => hBi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
  set V := cls W c i with hV
  have hVk : V.card = k := h.card_acc' hno hi hir
  have hVr : ∀ z ∈ V, c z ≠ r := fun z hz => by rw [(mem_cls.1 hz).2]; exact hir
  obtain ⟨v0, hv0, hv0n⟩ : ∃ v0 ∈ V, ∀ x ∈ cls W c r, ¬ F.Adj v0 x := by
    obtain ⟨X, hX, hXa⟩ := exists_out hcon hi hir
    have hXr : X ∈ A.erase i := mem_erase.2 (mem_rem.1 hX).1
    rw [hAe, mem_singleton] at hXr
    rw [hXr] at hXa
    exact (arc_iff.1 hXa).2
  have solo_r : ∀ z ∈ V, ∀ y ∈ B, SoloIn F V z y → ∃ x ∈ cls W c r, F.Adj z x := fun z hz y hy hs =>
    h.solo_nb hno hPc hPA hiP hq hy (dagger y hy) hi hz hs.2 (mem_singleton_self r)
  have low1 : ∀ z, (∃ x ∈ cls W c r, F.Adj z x) → 1 + deg F B z ≤ deg F W z := fun z hz => by
    have := h.lower hPA (y := z) (fun j hj => by rw [mem_singleton.1 hj]; exact hz)
    rwa [card_singleton] at this
  have low0 : ∀ z, deg F B z ≤ deg F W z := fun z =>
    card_le_card (filter_subset_filter _ h.bk_subset)
  obtain ⟨Nv, hNv⟩ : ∃ Nv : α → Prop, ∀ y, ¬ Nv y := ⟨fun _ => False, fun _ h => h⟩
  set sl : α → Finset α := fun z => B.filter fun y => SoloIn F V z y ∧ ¬ Nv y with hsl
  have msl : ∀ z y, y ∈ sl z ↔ y ∈ B ∧ SoloIn F V z y := fun z y => by
    rw [hsl, mem_filter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hNv y⟩⟩
  have slsub : ∀ z, sl z ⊆ B.filter (F.Adj z) := fun z y hy => by
    obtain ⟨h1, h2⟩ := (msl z y).1 hy
    exact mem_filter.2 ⟨h1, h2.1.symm⟩
  have sldeg : ∀ z, (sl z).card ≤ deg F B z := fun z => card_le_card (slsub z)
  -- no vertex is solo for two others
  have sl1 : ∀ z ∈ V, (sl z).card ≤ 1 := by
    intro z hz
    by_contra hlt
    obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.1 (not_le.1 hlt)
    obtain ⟨hy1B, hs1⟩ := (msl z y1).1 hy1
    obtain ⟨hy2B, hs2⟩ := (msl z y2).1 hy2
    have hzr := solo_r z hz y1 hy1B hs1
    have hd2 : deg F B z ≤ 2 := by
      have := low1 z hzr
      have := d3 z (mem_cls.1 hz).1 (hVr z hz)
      omega
    have hNz : ∀ v ∈ B, F.Adj z v → v = y1 ∨ v = y2 := by
      intro v hv hzv
      by_contra hne
      push Not at hne
      have hsub : ({v, y1, y2} : Finset α) ⊆ B.filter (F.Adj z) := by
        intro x hx
        rcases mem_insert.1 hx with e | hx
        · rw [e]; exact mem_filter.2 ⟨hv, hzv⟩
        rcases mem_insert.1 hx with e | hx
        · rw [e]; exact slsub z hy1
        · rw [mem_singleton.1 hx]; exact slsub z hy2
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem (by
        rw [mem_insert, mem_singleton, not_or]; exact hne), card_pair h12] at h3
      change _ ≤ deg F B z at h3
      omega
    have hvz : v0 ≠ z := fun e => by
      obtain ⟨x, hx, hadj⟩ := hzr
      exact hv0n x hx (e ▸ hadj)
    have hzB : z ∉ B := h.not_bk hi hz
    have hyV : ∀ y ∈ B, y ∉ V := fun y hy h' => h.not_bk hi h' hy
    have memI : ∀ v, v ∈ insert y1 (insert y2 (V.erase z)) ↔ v = y1 ∨ v = y2 ∨ (v ≠ z ∧ v ∈ V) :=
      fun v => by rw [mem_insert, mem_insert, mem_erase]
    have memY : ∀ v, v ∈ insert z ((B.erase y1).erase y2) ↔ v = z ∨ (v ≠ y2 ∧ v ≠ y1 ∧ v ∈ B) :=
      fun v => by rw [mem_insert, mem_erase, mem_erase]
    refine h.replace_finish hno (I0 := insert y1 (insert y2 (V.erase z)))
      (Y := insert z ((B.erase y1).erase y2)) hq hi hir (fun v => ?_) (fun v hv hv' => ?_) ?_ ?_
      (equit_one ?_ ?_) hPc hPA hiP (mem_singleton_self r)
      ((memI v0).2 (Or.inr (Or.inr ⟨hvz, hv0⟩))) hv0n
    · rw [memI, memY]
      constructor
      · rintro ((h | h | h) | (h | h))
        · exact Or.inr (h ▸ hy1B)
        · exact Or.inr (h ▸ hy2B)
        · exact Or.inl h.2
        · exact Or.inl (by rw [h]; exact hz)
        · exact Or.inr h.2.2
      · rintro (h | h)
        · by_cases e : v = z
          · exact Or.inr (Or.inl e)
          · exact Or.inl (Or.inr (Or.inr ⟨e, h⟩))
        · by_cases e1 : v = y1
          · exact Or.inl (Or.inl e1)
          by_cases e2 : v = y2
          · exact Or.inl (Or.inr (Or.inl e2))
          · exact Or.inr (Or.inr ⟨e2, e1, h⟩)
    · rcases (memY v).1 hv' with e | e
      · rcases (memI v).1 hv with e' | e' | e'
        · exact hzB (e ▸ e' ▸ hy1B)
        · exact hzB (e ▸ e' ▸ hy2B)
        · exact e'.1 e
      · rcases (memI v).1 hv with e' | e' | e'
        · exact e.2.1 e'
        · exact e.1 e'
        · exact hyV v e.2.2 e'.2
    · have a1 : ∀ b, (b ≠ z ∧ b ∈ V) → ¬ F.Adj y1 b := fun b hb h => hb.1 (hs1.2 b hb.2 h)
      have a2 : ∀ b, (b ≠ z ∧ b ∈ V) → ¬ F.Adj y2 b := fun b hb h => hb.1 (hs2.2 b hb.2 h)
      intro a ha b hb hab
      rcases (memI a).1 ha with ha' | ha' | ha' <;> rcases (memI b).1 hb with hb' | hb' | hb'
      · exact hab.ne (ha'.trans hb'.symm)
      · exact hBi y1 hy1B y2 hy2B (ha' ▸ hb' ▸ hab)
      · exact a1 b hb' (ha' ▸ hab)
      · exact hBi y1 hy1B y2 hy2B (ha' ▸ hb' ▸ hab.symm)
      · exact hab.ne (ha'.trans hb'.symm)
      · exact a2 b hb' (ha' ▸ hab)
      · exact a1 a ha' (hb' ▸ hab.symm)
      · exact a2 a ha' (hb' ▸ hab.symm)
      · exact h.indep a ha'.2 b hb'.2 hab
    · rw [card_insert_of_notMem, card_insert_of_notMem
        (fun h => hyV y2 hy2B (mem_of_mem_erase h)), card_erase_add_one hz, hVk]
      rw [mem_insert, not_or]
      exact ⟨h12, fun h => hyV y1 hy1B (mem_of_mem_erase h)⟩
    · rw [card_insert_of_notMem (fun h => hzB (mem_of_mem_erase (mem_of_mem_erase h))),
        card_erase_add_one (mem_erase.2 ⟨h12.symm, hy2B⟩), card_erase_of_mem hy1B, hBk]
      omega
    · intro a ha b hb hab
      rcases (memY a).1 ha with ha' | ha' <;> rcases (memY b).1 hb with hb' | hb'
      · exact hab.ne (ha'.trans hb'.symm)
      · rcases hNz b hb'.2.2 (ha' ▸ hab) with e | e
        · exact hb'.2.1 e
        · exact hb'.1 e
      · rcases hNz a ha'.2.2 (hb' ▸ hab.symm) with e | e
        · exact ha'.2.1 e
        · exact ha'.1 e
      · exact hBi a ha'.2.2 b hb'.2.2 hab
  by_cases hboth : w1 ∈ V ∧ w2 ∈ V
  · -- all vertices outside are normal, so each is solo
    have hsub : B ⊆ V.biUnion sl := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := h.nb_bk hy hi
      refine mem_biUnion.2 ⟨z, hz, (msl z y).2 ⟨hy, hyz, ?_⟩⟩
      have hyW := (mem_bk.1 hy).1
      have hyr : c y ≠ r := fun e => (mem_bk.1 hy).2 (e ▸ hrA)
      have hyn : deg F W y ≤ 2 := nrm y hyW hyr (fun e => h.not_bk hi hboth.1 (e ▸ hy))
        (fun e => h.not_bk hi hboth.2 (e ▸ hy))
      have hnb : nb F W c y i ≤ 1 := by
        by_contra hlt
        have := h.lower2 hy hi (by omega)
        rw [← hA] at this
        omega
      intro v hv hyv
      exact card_le_one.1 hnb v (mem_filter.2 ⟨hv, hyv⟩) z (mem_filter.2 ⟨hz, hyz⟩)
    have h3 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ 1 sl1)
    rw [hBk, hVk] at h3
    omega
  · have hcount := half_count (F := F) (B := B) (V := V) Nv (fun y hy => h.nb_bk hy hi)
    have e0 : (B.filter Nv).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun y _ => hNv y
    rw [e0, add_zero, hBk] at hcount
    change 2 * (1 * k + 1) ≤ ∑ z ∈ V, (deg F B z + (sl z).card) at hcount
    have val : ∀ z ∈ V, deg F B z + (sl z).card ≤ 2 + if z = w1 ∨ z = w2 then 1 else 0 := by
      intro z hz
      have hzW := (mem_cls.1 hz).1
      have a1 := sl1 z hz
      rcases (sl z).eq_empty_or_nonempty with he | ⟨y, hy⟩
      · have := low0 z
        rw [he, card_empty]
        split_ifs with e
        · have := d3 z hzW (hVr z hz); omega
        · push Not at e
          have := nrm z hzW (hVr z hz) e.1 e.2; omega
      · obtain ⟨hyB, hys⟩ := (msl z y).1 hy
        have := low1 z (solo_r z hz y hyB hys)
        split_ifs with e
        · have := d3 z hzW (hVr z hz); omega
        · push Not at e
          have := nrm z hzW (hVr z hz) e.1 e.2; omega
    have h3 := hcount.trans (sum_le_sum val)
    rw [sum_add_distrib, sum_const, smul_eq_mul, hVk, ← card_filter] at h3
    have h4 : (V.filter fun z => z = w1 ∨ z = w2).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha, ha'⟩ := mem_filter.1 ha
      obtain ⟨hb, hb'⟩ := mem_filter.1 hb
      rcases ha' with e | e <;> rcases hb' with e' | e'
      · rw [e, e']
      · exact absurd ⟨e ▸ ha, e' ▸ hb⟩ hboth
      · exact absurd ⟨e' ▸ hb, e ▸ ha⟩ hboth
      · rw [e, e']
    omega

/-- **`m = 3`, complement form**: degrees at most `4, 3, 3` and `2` otherwise, any class size -/
theorem threeHigh (k : ℕ) (F : SimpleGraph α) (W : Finset α) (u w1 w2 : α) (hu1 : u ≠ w1)
    (hu2 : u ≠ w2) (h12 : w1 ≠ w2) (hW : W.card = k * 3) (hu : deg F W u ≤ 4)
    (h1 : deg F W w1 ≤ 3) (h2 : deg F W w2 ≤ 3)
    (hn : ∀ v ∈ W, v ≠ u → v ≠ w1 → v ≠ w2 → deg F W v ≤ 2) : ∃ c, Equit F W 3 k c := by
  induction h : ∑ v ∈ W, deg F W v using Nat.strong_induction_on generalizing F with
  | _ e ih =>
    by_cases hs1 : w1 ∉ W ∨ deg F W w1 ≤ 2
    · refine twoHigh 3 k F W u w2 hu2 hW (by omega) (by omega) fun v hv a b => ?_
      by_cases e1 : v = w1
      · exact hs1.elim (fun h => absurd (e1 ▸ hv) h) fun h => by rw [e1]; omega
      · have := hn v hv a e1 b; omega
    by_cases hs2 : w2 ∉ W ∨ deg F W w2 ≤ 2
    · refine twoHigh 3 k F W u w1 hu1 hW (by omega) (by omega) fun v hv a b => ?_
      by_cases e1 : v = w2
      · exact hs2.elim (fun h => absurd (e1 ▸ hv) h) fun h => by rw [e1]; omega
      · have := hn v hv a b e1; omega
    by_cases hsu : u ∉ W ∨ deg F W u ≤ 2
    · refine twoHigh 3 k F W w1 w2 h12 hW (by omega) (by omega) fun v hv a b => ?_
      by_cases e1 : v = u
      · exact hsu.elim (fun h => absurd (e1 ▸ hv) h) fun h => by rw [e1]; omega
      · have := hn v hv e1 a b; omega
    push Not at hs1 hs2 hsu
    by_contra hno
    obtain ⟨x, hx⟩ : (((W.filter (F.Adj u)).erase w1).erase w2).Nonempty := by
      refine card_pos.1 ?_
      have a1 := pred_card_le_card_erase (s := (W.filter (F.Adj u)).erase w1) (a := w2)
      have a2 := pred_card_le_card_erase (s := W.filter (F.Adj u)) (a := w1)
      have a3 : 3 ≤ (W.filter (F.Adj u)).card := hsu.2
      omega
    obtain ⟨hx2, hx⟩ := mem_erase.1 hx
    obtain ⟨hx1, hx⟩ := mem_erase.1 hx
    obtain ⟨hxW, hux⟩ := mem_filter.1 hx
    obtain ⟨F', g1, _, g3, g4, g5⟩ := del_edge hsu.1 hxW hux
    have hc := ih _ (h ▸ g3) F' ((g1 u).trans hu) ((g1 w1).trans h1) ((g1 w2).trans h2)
      (fun v hv a b c => (g1 v).trans (hn v hv a b c)) rfl
    obtain ⟨S, hSW, huS, _, hSk, hSi, hst⟩ := start (r := 0) hsu.1 hxW hux g4 g5 hc
      (by have := hn x hxW hux.ne.symm hx1 hx2; omega) (by omega) hno
    clear hc g1 g3 g4 g5
    -- `H`: the two middle vertices
    obtain ⟨H, hH⟩ : ∃ H : α → Prop, ∀ v, H v ↔ v = w1 ∨ v = w2 := ⟨_, fun _ => Iff.rfl⟩
    have Hn : ∀ v ∈ W, v ≠ u → ¬ H v → deg F W v ≤ 2 := fun v hv a b => by
      rw [hH] at b; push Not at b; exact hn v hv a b.1 b.2
    have H3 : ∀ v, H v → deg F W v ≤ 3 := fun v hv => by
      rcases (hH v).1 hv with e | e
      · rw [e]; exact h1
      · rw [e]; exact h2
    have Hu : ¬ H u := fun h => ((hH u).1 h).elim hu1 hu2
    have H2 : ∀ X : Finset α, (X.filter H).card ≤ 2 := fun X => by
      refine (card_le_card (t := {w1, w2}) fun v hv => ?_).trans card_le_two
      rw [mem_insert, mem_singleton]
      exact (hH v).1 (mem_filter.1 hv).2
    have key : ∀ n, ∀ S ⊆ W, u ∈ S → S.card + 1 = k → (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) →
        (∃ c, Stt F W 3 k 0 S c) → (S.filter H).card = n → False := by
      intro n
      induction n with
      | zero =>
        intro S hSW huS hSk hSi hst hS0
        refine hno (main3 h12 (fun v hv hvS a b => hn v hv (fun e => hvS (e ▸ huS)) a b) h1 h2 hst ?_)
        by_contra hdom
        push Not at hdom
        have d1 := dom_le hSW hSi hdom
        have d2 := sum_deg_le (m := 3) (b := 4) huS hSk (fun s hs hsu => by
          have : ¬ H s := fun hh => by
            rw [card_eq_zero] at hS0
            exact notMem_empty s (hS0 ▸ mem_filter.2 ⟨hs, hh⟩)
          have := Hn s (hSW hs) hsu this
          omega) hu
        rw [card_sdiff_of_subset hSW, hW] at d1
        have := card_pos.2 ⟨u, huS⟩
        omega
      | succ n ihn =>
        intro S hSW huS hSk hSi hst hSn
        have hdom : ∀ y ∈ W, y ∉ S → ∃ s ∈ S, F.Adj y s := by
          by_contra hcon
          push Not at hcon
          exact hno (main3 h12 (fun v hv hvS a b => hn v hv (fun e => hvS (e ▸ huS)) a b) h1 h2 hst
            hcon)
        obtain ⟨w, hwf⟩ : (S.filter H).Nonempty := card_pos.1 (by omega)
        obtain ⟨hwS, hwH⟩ := mem_filter.1 hwf
        have huw : u ≠ w := fun e => Hu (e ▸ hwH)
        have fe : (S.erase w).filter H = (S.filter H).erase w := by
          ext v
          rw [mem_filter, mem_erase, mem_erase, mem_filter, and_assoc]
        have huSe : u ∈ S.erase w := mem_erase.2 ⟨huw, huS⟩
        have hwW := hSW hwS
        -- a normal vertex whose only neighbour in `S` is `w`
        obtain ⟨y, hyW, hyS, hyH, hyn⟩ :
            ∃ y ∈ W, y ∉ S ∧ ¬ H y ∧ ∀ s ∈ S.erase w, ¬ F.Adj y s := by
          by_contra hcon
          push Not at hcon
          set R := (W \ S).filter fun v => ¬ H v with hR
          have hRd : Disjoint R (S.erase w) := disjoint_left.2 fun v hv hv' =>
            (mem_sdiff.1 (mem_filter.1 hv).1).2 (mem_of_mem_erase hv')
          have hRW : R ∪ S.erase w ⊆ W := union_subset ((filter_subset _ _).trans sdiff_subset)
            ((erase_subset _ _).trans hSW)
          have d1 := dom_le (F := F) (W := R ∪ S.erase w) (S := S.erase w) subset_union_right
            (fun a ha b hb => hSi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
            (fun y hy hyS => by
              have hyR := (mem_union.1 hy).resolve_right hyS
              obtain ⟨hyR, hyH⟩ := mem_filter.1 hyR
              obtain ⟨a, b⟩ := mem_sdiff.1 hyR
              exact hcon y a b hyH)
          rw [union_sdiff_cancel_right hRd] at d1
          have d2 : ∑ s ∈ S.erase w, deg F (R ∪ S.erase w) s ≤
              ∑ s ∈ S.erase w, (2 + (if s = u then 2 else 0) + if H s then 1 else 0) := by
            refine sum_le_sum fun s hs => ?_
            have a1 : deg F (R ∪ S.erase w) s ≤ deg F W s :=
              card_le_card (filter_subset_filter _ hRW)
            have hsW := hSW (mem_of_mem_erase hs)
            by_cases e1 : s = u
            · rw [if_pos e1]; have : deg F W s ≤ 4 := e1 ▸ hu; omega
            by_cases e2 : H s
            · rw [if_pos e2]; have := H3 s e2; omega
            · have := Hn s hsW e1 e2; omega
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', if_pos huSe,
            ← card_filter, card_erase_of_mem hwS] at d2
          change _ ≤ (S.card - 1) * 2 + 2 + ((S.erase w).filter H).card at d2
          have d3 : R.card + ((W \ S).filter H).card = (W \ S).card := by
            rw [add_comm]; exact card_filter_add_card_filter_not _
          have d4 : ((W \ S).filter H).card + (S.filter H).card ≤ 2 := by
            rw [← card_union_of_disjoint, ← filter_union]
            · exact H2 _
            · exact disjoint_left.2 fun v hv hv' =>
                (mem_sdiff.1 (mem_filter.1 hv).1).2 (mem_filter.1 hv').1
          have d5 : ((S.erase w).filter H).card + 1 = (S.filter H).card := by
            rw [fe, card_erase_add_one hwf]
          rw [card_sdiff_of_subset hSW, hW] at d3
          have := card_pos.2 ⟨u, huSe⟩
          rw [card_erase_of_mem hwS] at this
          omega
        have hyu : ∀ s ∈ S, F.Adj y s → s = w := fun s hs hadj => by
          by_contra hne
          exact hyn s (mem_erase.2 ⟨hne, hs⟩) hadj
        obtain ⟨s, hs, hys⟩ := hdom y hyW hyS
        have hyw : F.Adj y w := hyu s hs hys ▸ hys
        -- the other middle vertex
        obtain ⟨b, hb⟩ : ∃ b, ∀ v, H v → v = w ∨ v = b := by
          rcases (hH w).1 hwH with e | e
          · exact ⟨w2, fun v hv => by rw [e]; exact (hH v).1 hv⟩
          · exact ⟨w1, fun v hv => by rw [e]; exact ((hH v).1 hv).symm⟩
        have nb' : ∀ v ∈ W, v ∉ S → v ≠ b → deg F W v + 1 ≤ 3 := fun v hv hvS hvb => by
          have : ¬ H v := fun hh => (hb v hh).elim (fun e => hvS (e ▸ hwS)) hvb
          have := Hn v hv (fun e => hvS (e ▸ huS)) this
          omega
        have hrest : ∃ d, Equit F ((W \ S).erase y) (3 - 1) k d := by
          have nY : ∀ v ∈ (W \ S).erase y, v ≠ b → deg F ((W \ S).erase y) v + 1 ≤ 2 :=
            fun v hv hvb => by
              obtain ⟨hvW, hvS⟩ := mem_sdiff.1 (mem_of_mem_erase hv)
              have := deg_rest (y := y) hSW (hdom v hvW hvS)
              have := nb' v hvW hvS hvb
              omega
          by_cases hbm : b ∈ W ∧ b ∉ S
          · refine oneHigh 2 k F _ b (card_rest hW (by omega) hSW hSk hyW hyS) ?_ nY
            have a1 := deg_rest (y := y) hSW (hdom b hbm.1 hbm.2)
            have a2 : deg F W b ≤ 3 := by
              by_cases hh : H b
              · exact H3 b hh
              · exact (Hn b hbm.1 (fun e => hbm.2 (e ▸ huS)) hh).trans (by omega)
            omega
          · refine hs_all α 2 F _ k (card_rest hW (by omega) hSW hSk hyW hyS) fun v hv => ?_
            exact nY v hv fun e => hbm (e ▸ mem_sdiff.1 (mem_of_mem_erase hv))
        have hst' := swap_root' (r := 0) b (by omega) (by omega) hSW hwS hSk hSi nb'
          (by have := H3 w hwH; omega) hrest hyW hyS hyw hyu hno
        refine ihn (insert y (S.erase w)) (insert_subset hyW ((erase_subset _ _).trans hSW))
          (mem_insert_of_mem huSe) ?_ ?_ hst' ?_
        · rw [card_insert_of_notMem (fun h => hyS (mem_of_mem_erase h)), card_erase_add_one hwS, hSk]
        · intro a ha b hb hab
          rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
          · exact hab.ne (ha'.trans hb'.symm)
          · exact hyn b hb' (ha' ▸ hab)
          · exact hyn a ha' (hb' ▸ hab.symm)
          · exact hSi a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
        · rw [filter_insert, if_neg hyH, fe, card_erase_of_mem hwf, hSn]
          rfl
    exact key _ S hSW huS hSk hSi hst rfl

end CliqueFactors

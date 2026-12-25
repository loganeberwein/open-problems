import CliqueFactors.Two.Gen

/-!
# Two deficient vertices, part 6: a root containing every high vertex; one high vertex on any set
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W S : Finset α} {c : α → ℕ} {m k r p : ℕ}

/-- a rooted colouring with root class exactly `S` -/
def Stt (F : SimpleGraph α) (W : Finset α) (m k r : ℕ) (S : Finset α) (c : α → ℕ) : Prop :=
  ∃ p, p ≠ r ∧ Big F W m k r p c ∧ cls W c r = S

theorem exists_max {Q : (α → ℕ) → Prop} (f : (α → ℕ) → ℕ) (N : ℕ) (hN : ∀ c, f c ≤ N)
    (h : ∃ c, Q c) : ∃ c, Q c ∧ ∀ c', Q c' → f c' ≤ f c := by
  let P : ℕ → Prop := fun a => ∃ c, Q c ∧ f c = a
  obtain ⟨c0, h0⟩ := h
  have hP : P (Nat.findGreatest P N) := Nat.findGreatest_spec (hN c0) ⟨c0, h0, rfl⟩
  obtain ⟨c, hc, ha⟩ := hP
  exact ⟨c, hc, fun c' h' => ha ▸ Nat.le_findGreatest (hN c') ⟨c', h', rfl⟩⟩

theorem acc_card_le (c : α → ℕ) : (Acc F W c m r).card ≤ m :=
  (card_filter_le _ _).trans (card_range m).le

/-- if some vertex outside the root has no neighbour in it, two classes are accessible -/
theorem two_le_acc (h : Big F W m k r p c) {y : α} (hy : y ∈ W) (hyr : y ∉ cls W c r)
    (hnb : ∀ s ∈ cls W c r, ¬ F.Adj y s) : 2 ≤ (Acc F W c m r).card := by
  have hne : c y ≠ r := fun e => hyr (mem_cls.2 ⟨hy, e⟩)
  have h1 : c y ∈ Acc F W c m r := acc_closed h.lt h.root_mem
    (arc_iff.2 ⟨hne, y, mem_cls.2 ⟨hy, rfl⟩, hnb⟩)
  have : ({c y, r} : Finset ℕ) ⊆ Acc F W c m r := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · exact h1
    · rw [mem_singleton.1 hj]; exact h.root_mem
  have := card_le_card this
  rwa [card_pair hne] at this

/-- **All high vertices in the root.** If every vertex outside `S` has degree at most `m - 1`, some
vertex outside `S` has no neighbour in `S`, and a rooted colouring with root `S` exists, then an
equitable colouring exists. -/
theorem main1 (hst : ∃ c, Stt F W m k r S c) (hn : ∀ v ∈ W, v ∉ S → deg F W v + 1 ≤ m)
    (hy0 : ∃ y ∈ W, y ∉ S ∧ ∀ s ∈ S, ¬ F.Adj y s) : ∃ c, Equit F W m k c := by
  by_contra hno
  obtain ⟨c, ⟨p, hpr, h, hS⟩, hmax⟩ := exists_max (Q := Stt F W m k r S)
    (fun c => (Acc F W c m r).card) m acc_card_le hst
  obtain ⟨y0, hy0W, hy0S, hy0n⟩ := hy0
  have h2 : 2 ≤ (Acc F W c m r).card :=
    two_le_acc h hy0W (hS ▸ hy0S) (hS ▸ hy0n)
  obtain ⟨q, hq1, hq, hBk⟩ := h.card_bk hno
  have hcon := acc_conn (F := F) h.rm h.lt
  obtain ⟨U, hU, D, hD, hDne, hUD, _, hDc, hDU⟩ := min_cut hcon r (cut_root hcon h2)
  have notS : ∀ j, j ≠ r → ∀ v ∈ cls W c j, v ∉ S := fun j hj v hv hvS => by
    rw [← hS] at hvS
    exact hj ((mem_cls.1 hv).2.symm.trans (mem_cls.1 hvS).2)
  have hDn : ∀ z ∈ W, c z ∈ D → deg F W z + 1 ≤ m := fun z hz hzD =>
    hn z hz (notS _ (hDc _ hzD).1 z (mem_cls.2 ⟨hz, rfl⟩))
  obtain ⟨c', p', g1, g2, g3, g4, _⟩ := h.gen1 hno hq1 hq hBk hD hDne hDc
    (fun y hy => hn y (mem_bk.1 hy).1 (notS (c y) (fun e => (mem_bk.1 hy).2 (e ▸ h.root_mem)) y
      (mem_cls.2 ⟨(mem_bk.1 hy).1, rfl⟩))) hDn
    (by
      intro hlt z hz hzD
      have hsub : ((Acc F W c m r) \ insert U D) ⊆ Acc F W c m r := sdiff_subset
      have h1 := h.lower hsub (y := z) (by
        intro j hj
        obtain ⟨hjA, hjn⟩ := mem_sdiff.1 hj
        rw [mem_insert, not_or] at hjn
        by_contra hcon'
        push Not at hcon'
        exact hDU _ hzD j hjA hjn.1 hjn.2
          (arc_iff.2 ⟨fun e => hjn.2 (e ▸ hzD), z, mem_cls.2 ⟨hz, rfl⟩, hcon'⟩))
      rw [card_sdiff_of_subset (insert_subset hU hD), card_insert_of_notMem hUD] at h1
      have h3 := card_le_card (insert_subset hU hD)
      rw [card_insert_of_notMem hUD] at h3
      have := hDn z hz hzD
      omega)
  have := hmax c' ⟨p', g1, g2, g3.trans hS⟩
  omega

/-! ### Dominating roots -/

/-- counting the edges out of an independent set -/
theorem dom_count (hSW : S ⊆ W) (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) :
    ∑ y ∈ W \ S, (S.filter (F.Adj y)).card = ∑ s ∈ S, deg F W s := by
  rw [sum_nb_comm]
  refine sum_congr rfl fun s hs => ?_
  unfold deg
  congr 1
  ext v
  rw [mem_filter, mem_filter, mem_sdiff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hv => hS s hs v hv h.2⟩, h.2⟩⟩

theorem dom_le (hSW : S ⊆ W) (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b)
    (hdom : ∀ y ∈ W, y ∉ S → ∃ s ∈ S, F.Adj y s) : (W \ S).card ≤ ∑ s ∈ S, deg F W s := by
  rw [← dom_count hSW hS, card_eq_sum_ones]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
  obtain ⟨s, hs, h⟩ := hdom y h1 h2
  exact card_pos.2 ⟨s, mem_filter.2 ⟨hs, h⟩⟩

/-- colourings of `F` minus an edge -/
theorem del_edge {u x : α} (hu : u ∈ W) (hx : x ∈ W) (hux : F.Adj u x) :
    ∃ F' : SimpleGraph α, (∀ v, deg F' W v ≤ deg F W v) ∧ deg F' W u + 1 ≤ deg F W u ∧
      (∑ v ∈ W, deg F' W v < ∑ v ∈ W, deg F W v) ∧ (∀ a b, F'.Adj a b → F.Adj a b) ∧
      ∀ a b, F.Adj a b → ¬ (s(a, b) = s(u, x)) → F'.Adj a b := by
  obtain ⟨F', hF'⟩ : ∃ F' : SimpleGraph α, ∀ a b, F'.Adj a b ↔ F.Adj a b ∧ ¬ (s(a, b) = s(u, x)) :=
    ⟨F.deleteEdges {s(u, x)}, fun a b => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]⟩
  have sub : ∀ v, W.filter (F'.Adj v) ⊆ W.filter (F.Adj v) := by
    intro v w hw
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨h1, ((hF' _ _).1 h2).1⟩
  have lt : deg F' W u < deg F W u := by
    refine card_lt_card ((ssubset_iff_of_subset (sub u)).2 ⟨x, mem_filter.2 ⟨hx, hux⟩, fun h => ?_⟩)
    exact ((hF' _ _).1 (mem_filter.1 h).2).2 rfl
  exact ⟨F', fun v => card_le_card (sub v), lt,
    sum_lt_sum (fun v _ => card_le_card (sub v)) ⟨u, hu, lt⟩, fun a b h => ((hF' _ _).1 h).1,
    fun a b h1 h2 => (hF' _ _).2 ⟨h1, h2⟩⟩

/-- a vertex set coloured by `d`, plus a root `S`, gives a rooted colouring -/
theorem stt_of_over {Y : Finset α} {q n0 : ℕ} {d : α → ℕ} (hq : q + 1 = m) (hr : r < m)
    (hcov : ∀ v, (v ∈ Y ∨ v ∈ S) ↔ v ∈ W) (hdis : ∀ v ∈ S, v ∉ Y)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) (hSk : S.card + 1 = k) (hd : Over F Y q k n0 d) :
    ∃ c, Stt F W m k r S c := by
  obtain ⟨c', p', h1, h2, h3, _⟩ := change_out (F := F) (W := W) (k := k) (r := r) (J := {r})
    (I := fun _ => S) hr (mem_singleton_self r) (singleton_subset_iff.2 (mem_range.2 hr))
    (by rw [card_singleton]; exact hq) (fun v => by simpa using hcov v)
    (fun _ _ => hdis)
    (fun i hi j hj _ _ _ => (mem_singleton.1 hi).trans (mem_singleton.1 hj).symm)
    (fun _ _ => hS) (fun j hj => by rw [if_pos (mem_singleton.1 hj)]; exact hSk) hd
  exact ⟨c', p', fun e => h1 (mem_singleton.2 e), h2, h3 r (mem_singleton_self r)⟩

/-- remove one class -/
theorem equit_sdiff {i0 : ℕ} (hc : Equit F W m k c) (hi0 : i0 < m) :
    ∃ d, Equit F (W \ cls W c i0) (m - 1) k d := by
  set d : α → ℕ := fun v => if c v < i0 then c v else c v - 1 with hd
  have memR : ∀ v, v ∈ W \ cls W c i0 ↔ v ∈ W ∧ c v ≠ i0 := fun v => by
    rw [mem_sdiff, mem_cls]
    exact ⟨fun h => ⟨h.1, fun e => h.2 ⟨h.1, e⟩⟩, fun h => ⟨h.1, fun e => h.2 e.2⟩⟩
  refine ⟨d, fun v hv => ?_, fun a ha b hb hab heq => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := (memR v).1 hv
    have := hc.1 v h1
    simp only [hd]
    split <;> omega
  · obtain ⟨haW, ha0⟩ := (memR a).1 ha
    obtain ⟨hbW, hb0⟩ := (memR b).1 hb
    have hne : c a ≠ c b := hc.2.1 a haW b hbW hab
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
    exact hc.2.2 _ (by split <;> omega)

/-- **Start.** If deleting an edge `ux` allows an equitable colouring, then either `F` has one, or
there is a rooted colouring whose root contains `u`; `S ∪ {x}` is the class of `u`. -/
theorem start {u x : α} {F' : SimpleGraph α} (hu : u ∈ W) (hx : x ∈ W) (hux : F.Adj u x)
    (hsub : ∀ a b, F'.Adj a b → F.Adj a b)
    (hF' : ∀ a b, F.Adj a b → ¬ (s(a, b) = s(u, x)) → F'.Adj a b)
    (hc : ∃ c, Equit F' W m k c) (hxdeg : deg F W x + 1 ≤ m) (hr : r < m)
    (hno : ¬ ∃ c, Equit F W m k c) :
    ∃ S ⊆ W, u ∈ S ∧ x ∉ S ∧ S.card + 1 = k ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) ∧
      ∃ c, Stt F W m k r S c := by
  obtain ⟨c, hc⟩ := hc
  have hcol : c u = c x := by
    by_contra hcol
    refine hno ⟨c, hc.1, fun a ha b hb hab heq => ?_, hc.2.2⟩
    by_cases hs : s(a, b) = s(u, x)
    · rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at heq; exact hcol heq
      · rw [h1, h2] at heq; exact hcol heq.symm
    · exact hc.2.1 a ha b hb (hF' a b hab hs) heq
  have hi0 := hc.1 u hu
  set K := cls W c (c u) with hK
  have hxK : x ∈ K := mem_cls.2 ⟨hx, hcol.symm⟩
  have huS : u ∈ K.erase x := mem_erase.2 ⟨hux.ne, mem_cls.2 ⟨hu, rfl⟩⟩
  have hKk : K.card = k := hc.2.2 _ hi0
  have indS : ∀ a ∈ K.erase x, ∀ b ∈ K.erase x, ¬ F.Adj a b := by
    intro a ha b hb hab
    obtain ⟨hax, ha⟩ := mem_erase.1 ha
    obtain ⟨hbx, hb⟩ := mem_erase.1 hb
    refine hc.2.1 a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 (hF' a b hab fun hs => ?_)
      ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)
    rcases Sym2.eq_iff.1 hs with ⟨_, h⟩ | ⟨h, _⟩
    · exact hbx h
    · exact hax h
  have hSk : (K.erase x).card + 1 = k := by rw [card_erase_add_one hxK, hKk]
  obtain ⟨d, hd⟩ := equit_sdiff hc hi0
  have hd' : Equit F (W \ K) (m - 1) k d := by
    refine ⟨hd.1, fun a ha b hb hab => hd.2.1 a ha b hb (hF' a b hab fun hs => ?_), hd.2.2⟩
    rcases Sym2.eq_iff.1 hs with ⟨_, h⟩ | ⟨h, _⟩
    · exact (mem_sdiff.1 hb).2 (h ▸ hxK)
    · exact (mem_sdiff.1 ha).2 (h ▸ hxK)
  have hdegx : deg F (W \ K) x < m - 1 := by
    have : deg F (W \ K) x < deg F W x := by
      refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ sdiff_subset)).2
        ⟨u, mem_filter.2 ⟨hu, hux.symm⟩, fun h => ?_⟩)
      exact (mem_sdiff.1 (mem_filter.1 h).1).2 (mem_of_mem_erase huS)
    omega
  obtain ⟨d', n0, hd''⟩ := insert_free hd' (fun h => (mem_sdiff.1 h).2 hxK) hdegx
  have hKW : K ⊆ W := filter_subset _ _
  refine ⟨K.erase x, (erase_subset _ _).trans hKW, huS, notMem_erase _ _, hSk, indS,
    stt_of_over (q := m - 1) (by omega) hr (fun v => ?_) (fun v hv hv' => ?_) indS hSk hd''⟩
  · rw [mem_insert, mem_sdiff, mem_erase]
    constructor
    · rintro ((h | h) | h)
      · exact h ▸ hx
      · exact h.1
      · exact hKW h.2
    · intro hv
      by_cases h1 : v = x
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v ∈ K
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Or.inr ⟨hv, h2⟩)
  · rcases mem_insert.1 hv' with h | h
    · exact (mem_erase.1 hv).1 h
    · exact (mem_sdiff.1 h).2 (mem_of_mem_erase hv)

/-- the degree sum of a root with one high vertex -/
theorem sum_deg_le {w : α} {b : ℕ} (hw : w ∈ S) (hSk : S.card + 1 = k)
    (hn : ∀ s ∈ S, s ≠ w → deg F W s + 1 ≤ m) (hwb : deg F W w ≤ b) :
    ∑ s ∈ S, deg F W s ≤ b + (k - 2) * (m - 1) := by
  rw [← add_sum_erase S _ hw]
  refine Nat.add_le_add hwb ?_
  have : ∑ s ∈ S.erase w, deg F W s ≤ (S.erase w).card * (m - 1) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs => ?_
    have := hn s (mem_of_mem_erase hs) (mem_erase.1 hs).1
    omega
  rwa [card_erase_of_mem hw, show S.card - 1 = k - 2 by omega] at this

/-- **One high vertex, on any vertex set.** -/
theorem oneHigh (m k : ℕ) (F : SimpleGraph α) (W : Finset α) (w : α) (hW : W.card = k * m)
    (hw : deg F W w + 2 ≤ 2 * m) (hn : ∀ v ∈ W, v ≠ w → deg F W v + 1 ≤ m) :
    ∃ c, Equit F W m k c := by
  induction h : ∑ v ∈ W, deg F W v using Nat.strong_induction_on generalizing F with
  | _ e ih =>
    by_cases hsmall : ¬ w ∈ W ∨ deg F W w + 1 ≤ m
    · refine hs_all α m F W k hW fun v hv => ?_
      by_cases hvw : v = w
      · exact hsmall.elim (fun h => absurd (hvw ▸ hv) h) (fun h => hvw ▸ h)
      · exact hn v hv hvw
    push Not at hsmall
    obtain ⟨hwW, hbig⟩ := hsmall
    by_contra hno
    obtain ⟨x, hx⟩ : (W.filter (F.Adj w)).Nonempty := by
      refine card_pos.1 ?_
      change 0 < deg F W w
      omega
    obtain ⟨hxW, hwx⟩ := mem_filter.1 hx
    obtain ⟨F', h1, _, h3, h4, h5⟩ := del_edge hwW hxW hwx
    have hc := ih _ (h ▸ h3) F' (by have := h1 w; omega)
      (fun v hv hvw => by have := h1 v; have := hn v hv hvw; omega) rfl
    obtain ⟨S, hSW, hwS, _, hSk, hSi, hst⟩ := start (r := 0) hwW hxW hwx h4 h5 hc
      (hn x hxW hwx.ne.symm) (by omega) hno
    refine hno (main1 hst (fun v hv hvS => hn v hv fun e => hvS (e ▸ hwS)) ?_)
    by_contra hdom
    push Not at hdom
    have d1 := dom_le hSW hSi hdom
    have d2 := sum_deg_le (b := 2 * (m - 1)) hwS hSk
      (fun s hs hsw => hn s (hSW hs) hsw) (by omega)
    rw [card_sdiff_of_subset hSW, hW] at d1
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk : 2 ≤ k := by have := card_pos.2 ⟨w, hwS⟩; omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have e1 : (k' + 2) * (m' + 1) = k' * m' + 2 * m' + k' + 2 := by ring
    simp only [Nat.add_sub_cancel] at d2
    omega

/-- a dominating root meeting the degree bound with equality -/
theorem dom_eq {w : α} {q : ℕ} (hW : W.card = k * q) (hq : 1 ≤ q) (hSW : S ⊆ W) (hwS : w ∈ S)
    (hSk : S.card + 1 = k) (hSi : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b)
    (hw : deg F W w + 1 ≤ 2 * q) (hn : ∀ v ∈ W, v ≠ w → deg F W v + 1 ≤ q)
    (hdom : ∀ y ∈ W, y ∉ S → ∃ s ∈ S, F.Adj y s) :
    (∀ s ∈ S, s ≠ w → deg F W s + 1 = q) ∧
      ∀ y ∈ W, y ∉ S → ∀ s ∈ S, ∀ t ∈ S, F.Adj y s → F.Adj y t → s = t := by
  have e0 := dom_count hSW hSi
  have hk : 2 ≤ k := by have := card_pos.2 ⟨w, hwS⟩; omega
  have tot : (2 * (q - 1) + 1) + (k - 2) * (q - 1) = (W \ S).card := by
    rw [card_sdiff_of_subset hSW, hW]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have e1 : (k' + 2) * (q' + 1) = k' * q' + 2 * q' + k' + 2 := by ring
    simp only [Nat.add_sub_cancel]
    omega
  have one : ∀ y ∈ W \ S, 1 ≤ (S.filter (F.Adj y)).card := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
    obtain ⟨s, hs, h⟩ := hdom y h1 h2
    exact card_pos.2 ⟨s, mem_filter.2 ⟨hs, h⟩⟩
  have d1 := dom_le hSW hSi hdom
  constructor
  · intro s hs hsw
    by_contra hne
    have hs1 := hn s (hSW hs) hsw
    have : ∑ s ∈ S, deg F W s < (2 * (q - 1) + 1) + (k - 2) * (q - 1) := by
      rw [← add_sum_erase S _ hwS]
      have lt : ∑ s ∈ S.erase w, deg F W s < ∑ s ∈ S.erase w, (q - 1) :=
        sum_lt_sum (fun s hs => by
          have := hn s (hSW (mem_of_mem_erase hs)) (mem_erase.1 hs).1; omega)
          ⟨s, mem_erase.2 ⟨hsw, hs⟩, by omega⟩
      rw [sum_const, smul_eq_mul, card_erase_of_mem hwS, show S.card - 1 = k - 2 by omega] at lt
      omega
    omega
  · intro y hy hyS s hs t ht hys hyt
    have d2 := sum_deg_le (b := 2 * (q - 1) + 1) hwS hSk
      (fun s hs hsw => hn s (hSW hs) hsw) (by omega)
    have hyR : y ∈ W \ S := mem_sdiff.2 ⟨hy, hyS⟩
    have : (S.filter (F.Adj y)).card ≤ 1 := by
      by_contra hlt
      have : ∑ y ∈ W \ S, 1 < ∑ y ∈ W \ S, (S.filter (F.Adj y)).card :=
        sum_lt_sum one ⟨y, hyR, by omega⟩
      rw [← card_eq_sum_ones] at this
      omega
    exact card_le_one.1 this s (mem_filter.2 ⟨hs, hys⟩) t (mem_filter.2 ⟨ht, hyt⟩)

/-- **The exceptional structure.** If the high vertex has degree `2q - 1` and there is no equitable
colouring, every non-neighbour `x` of `w` has degree `q - 1`, and no neighbour of `x` is adjacent to
`w`. -/
theorem exceptional {q : ℕ} {w : α} (hW : W.card = k * q) (hwW : w ∈ W)
    (hw : deg F W w + 1 ≤ 2 * q) (hn : ∀ v ∈ W, v ≠ w → deg F W v + 1 ≤ q)
    (hno : ¬ ∃ c, Equit F W q k c) {x : α} (hx : x ∈ W) (hxw : x ≠ w) (hwx : ¬ F.Adj w x) :
    q ≤ deg F W x + 1 ∧ ∀ v ∈ W, F.Adj x v → ¬ F.Adj w v := by
  have hq : 1 ≤ q := by omega
  -- the conclusion for a vertex of a root
  have conc : ∀ S ⊆ W, w ∈ S → S.card + 1 = k → (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) →
      (∃ c, Stt F W q k 0 S c) → x ∈ S →
      q ≤ deg F W x + 1 ∧ ∀ v ∈ W, F.Adj x v → ¬ F.Adj w v := by
    intro S hSW hwS hSk hSi hst hxS
    have hdom : ∀ y ∈ W, y ∉ S → ∃ s ∈ S, F.Adj y s := by
      by_contra hcon
      push Not at hcon
      exact hno (main1 hst (fun v hv hvS => hn v hv fun e => hvS (e ▸ hwS)) hcon)
    obtain ⟨h1, h2⟩ := dom_eq hW hq hSW hwS hSk hSi hw hn hdom
    refine ⟨(h1 x hxS hxw).ge, fun v hv hxv hwv => ?_⟩
    have hvS : v ∉ S := fun h => hSi x hxS v h hxv
    exact hxw (h2 v hv hvS x hxS w hwS hxv.symm hwv.symm)
  have hbig : 2 * q < deg F W w + 2 := by
    by_contra h
    exact hno (oneHigh q k F W w hW (by omega) hn)
  obtain ⟨x0, hx0⟩ : (W.filter (F.Adj w)).Nonempty := by
    refine card_pos.1 ?_
    change 0 < deg F W w
    omega
  obtain ⟨hx0W, hwx0⟩ := mem_filter.1 hx0
  obtain ⟨F', h1, h2, _, h4, h5⟩ := del_edge hwW hx0W hwx0
  have hc := oneHigh q k F' W w hW (by omega)
    (fun v hv hvw => by have := h1 v; have := hn v hv hvw; omega)
  obtain ⟨S, hSW, hwS, _, hSk, hSi, hst⟩ := start (r := 0) hwW hx0W hwx0 h4 h5 hc
    (hn x0 hx0W hwx0.ne.symm) (by omega) hno
  by_cases hxS : x ∈ S
  · exact conc S hSW hwS hSk hSi hst hxS
  have hdom : ∀ y ∈ W, y ∉ S → ∃ s ∈ S, F.Adj y s := by
    by_contra hcon
    push Not at hcon
    exact hno (main1 hst (fun v hv hvS => hn v hv fun e => hvS (e ▸ hwS)) hcon)
  obtain ⟨_, huniq⟩ := dom_eq hW hq hSW hwS hSk hSi hw hn hdom
  obtain ⟨s, hsS, hxs⟩ := hdom x hx hxS
  have hsw : s ≠ w := fun e => hwx (e ▸ hxs.symm)
  have hsW := hSW hsS
  have hxe : x ∉ S.erase s := fun h => hxS (mem_of_mem_erase h)
  -- colour the rest without `x` and put `s` back
  have cardR : ((W \ S).erase x).card = k * (q - 1) := by
    rw [card_erase_of_mem (mem_sdiff.2 ⟨hx, hxS⟩), card_sdiff_of_subset hSW, hW]
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
    omega
  obtain ⟨d, hd⟩ := hs_all α (q - 1) F ((W \ S).erase x) k cardR (by
    intro v hv
    obtain ⟨hvW, hvS⟩ := mem_sdiff.1 (mem_of_mem_erase hv)
    obtain ⟨t, htS, hvt⟩ := hdom v hvW hvS
    have h6 : deg F ((W \ S).erase x) v < deg F W v := by
      refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _
        ((erase_subset _ _).trans sdiff_subset))).2 ⟨t, mem_filter.2 ⟨hSW htS, hvt⟩, fun h => ?_⟩)
      exact (mem_sdiff.1 (mem_of_mem_erase (mem_filter.1 h).1)).2 htS
    have := hn v hvW fun e => hvS (e ▸ hwS)
    omega)
  have hsn : s ∉ (W \ S).erase x := fun h => (mem_sdiff.1 (mem_of_mem_erase h)).2 hsS
  obtain ⟨d', n0, hd'⟩ := insert_free hd hsn (by
    have h6 : deg F ((W \ S).erase x) s < deg F W s := by
      refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _
        ((erase_subset _ _).trans sdiff_subset))).2 ⟨x, mem_filter.2 ⟨hx, hxs.symm⟩, fun h => ?_⟩)
      exact (mem_erase.1 (mem_filter.1 h).1).1 rfl
    have := hn s hsW hsw
    omega)
  have ind' : ∀ a ∈ insert x (S.erase s), ∀ b ∈ insert x (S.erase s), ¬ F.Adj a b := by
    have xx : ∀ b ∈ S.erase s, ¬ F.Adj x b := fun b hb h =>
      (mem_erase.1 hb).1 (huniq x hx hxS b (mem_of_mem_erase hb) s hsS h hxs)
    intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact hab.ne (ha'.trans hb'.symm)
    · exact xx b hb' (ha' ▸ hab)
    · exact xx a ha' (hb' ▸ hab.symm)
    · exact hSi a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
  have card' : (insert x (S.erase s)).card + 1 = k := by
    rw [card_insert_of_notMem hxe, card_erase_add_one hsS, hSk]
  refine conc (insert x (S.erase s)) (insert_subset hx ((erase_subset _ _).trans hSW))
    (mem_insert_of_mem (mem_erase.2 ⟨hsw.symm, hwS⟩)) card' ind'
    (stt_of_over (q := q - 1) (by omega) (by omega) (fun v => ?_) (fun v hv hv' => ?_) ind' card' hd')
    (mem_insert_self _ _)
  · rw [mem_insert, mem_insert, mem_erase, mem_erase, mem_sdiff]
    constructor
    · rintro ((h | h) | (h | h))
      · exact h ▸ hsW
      · exact h.2.1
      · exact h ▸ hx
      · exact hSW h.2
    · intro hv
      by_cases h1 : v = x
      · exact Or.inr (Or.inl h1)
      by_cases h2 : v = s
      · exact Or.inl (Or.inl h2)
      by_cases h3 : v ∈ S
      · exact Or.inr (Or.inr ⟨h2, h3⟩)
      · exact Or.inl (Or.inr ⟨h1, hv, h3⟩)
  · rcases mem_insert.1 hv with h1 | h1 <;> rcases mem_insert.1 hv' with h2 | h2
    · exact hxS (h1 ▸ h2 ▸ hsS)
    · exact (mem_erase.1 h2).1 h1
    · exact (mem_erase.1 h1).1 h2
    · exact (mem_sdiff.1 (mem_of_mem_erase h2)).2 (mem_of_mem_erase h1)

end CliqueFactors

import CliqueFactors.Cert.Encode

/-!
# From the position statements to `RootedFour`

Any counterexample to `RootedFour α k` can be laid out on positions so that `x₂, x₃, x₄` are the
first vertices of their classes, `Z` meets the second class, and the class of `x₃` is not after the
class of `x₄`. So `RootedFour α k` follows from `NoCex` for the 18 placements.
-/

namespace CliqueFactors.Cert

open Finset
open scoped Classical

/-- first position of class `c` -/
def st (k c : ℕ) : ℕ := if c = 0 then 0 else if c = 1 then k + 1 else 2 * k + 1
/-- positions of `x₃` and `x₄` when `x₂, x₃, x₄` lie in classes `a, b, c` -/
def q3 (k a b : ℕ) : ℕ := st k b + if b = a then 1 else 0
def q4 (k a b c : ℕ) : ℕ := st k c + (if c = a then 1 else 0) + if c = b then 1 else 0

/-- the placement `a, b, c` fits into classes of sizes `k+1, k, k` -/
def Fits (k a b c : ℕ) : Prop :=
  ∀ j < 3, (if a = j then 1 else 0) + (if b = j then 1 else 0) + (if c = j then 1 else 0) ≤
    k + if j = 0 then 1 else 0

variable {α : Type*} {G : SimpleGraph α} {Y Z : Finset α} {k : ℕ} {d : α → ℕ}

theorem cl_eq (k i : ℕ) : cl k i = if i ≤ k then 0 else if i ≤ 2 * k then 1 else 2 := by
  unfold cl
  by_cases h : i ≤ k
  · rw [if_pos h, Nat.ble_eq_true_of_le h, cond_true]
  · rw [if_neg h, Bool.eq_false_iff.2 (fun e => h (Nat.le_of_ble_eq_true e)), cond_false]
    by_cases h' : i ≤ 2 * k
    · rw [if_pos h', Nat.ble_eq_true_of_le h', cond_true]
    · rw [if_neg h', Bool.eq_false_iff.2 (fun e => h' (Nat.le_of_ble_eq_true e)), cond_false]

theorem bp_eq (p2 p3 p4 i : ℕ) :
    bp p2 p3 p4 i = if i = p2 then 5 else if i = p3 ∨ i = p4 then 4 else 3 := by
  have hb : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := fun a b => by
    by_cases h : a = b
    · rw [decide_eq_true h, h]; exact Nat.beq_refl b
    · rw [decide_eq_false h]; exact Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)
  unfold bp
  rw [hb, hb, hb]
  by_cases h : i = p2 <;> by_cases h3 : i = p3 <;> by_cases h4 : i = p4 <;> simp [h, h3, h4]

/-- a layout: a bijection from the positions to `Y` that respects the classes -/
structure Lay (Y : Finset α) (k : ℕ) (d : α → ℕ) (f : ℕ → α) : Prop where
  inj : ∀ i < 3 * k + 1, ∀ j < 3 * k + 1, f i = f j → i = j
  mem : ∀ i < 3 * k + 1, f i ∈ Y
  surj : ∀ y ∈ Y, ∃ i < 3 * k + 1, f i = y
  col : ∀ i < 3 * k + 1, d (f i) = cl k i

theorem exists_lay [Nonempty α] (hd : ∀ v ∈ Y, d v < 3) (h0 : (cls Y d 0).card = k + 1)
    (h1 : (cls Y d 1).card = k) (h2 : (cls Y d 2).card = k) : ∃ f, Lay Y k d f := by
  set L := (cls Y d 0).toList ++ ((cls Y d 1).toList ++ (cls Y d 2).toList) with hL
  have l0 : (cls Y d 0).toList.length = k + 1 := by rw [length_toList, h0]
  have l1 : (cls Y d 1).toList.length = k := by rw [length_toList, h1]
  have l2 : (cls Y d 2).toList.length = k := by rw [length_toList, h2]
  have hlen : L.length = 3 * k + 1 := by rw [hL, List.length_append, List.length_append, l0, l1, l2]; omega
  have hmem : ∀ v, v ∈ L ↔ v ∈ Y := fun v => by
    rw [hL, List.mem_append, List.mem_append, mem_toList, mem_toList, mem_toList, mem_cls, mem_cls, mem_cls]
    constructor
    · rintro (h | h | h) <;> exact h.1
    · intro hv; have := hd v hv
      obtain e | e | e : d v = 0 ∨ d v = 1 ∨ d v = 2 := by omega
      · exact Or.inl ⟨hv, e⟩
      · exact Or.inr (Or.inl ⟨hv, e⟩)
      · exact Or.inr (Or.inr ⟨hv, e⟩)
  have hnd : L.Nodup := by
    have hsub : Y ⊆ L.toFinset := fun v hv => List.mem_toFinset.2 ((hmem v).2 hv)
    have hY : Y.card = 3 * k + 1 := by
      rw [card_eq_sum_card_fiberwise (f := d) (t := range 3) fun v hv => mem_coe.2 (mem_range.2 (hd v hv)),
        sum_range_succ, sum_range_succ, sum_range_one]
      change (cls Y d 0).card + (cls Y d 1).card + (cls Y d 2).card = _
      omega
    have a := card_le_card hsub
    have b := List.toFinset_card_le L
    have : L.toFinset.card = Multiset.card (L : Multiset α) := by rw [Multiset.coe_card]; omega
    exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 this)
  refine ⟨fun i => if h : i < L.length then L[i] else Classical.arbitrary α, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj e
    simp only [dif_pos (hlen ▸ hi : i < L.length), dif_pos (hlen ▸ hj : j < L.length)] at e
    exact (List.Nodup.getElem_inj_iff hnd).1 e
  · intro i hi
    simp only [dif_pos (hlen ▸ hi : i < L.length)]
    exact (hmem _).1 (List.getElem_mem _)
  · intro y hy
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((hmem y).2 hy)
    exact ⟨i, hlen ▸ hi, by simp only [dif_pos hi]; exact e⟩
  · intro i hi
    simp only [dif_pos (hlen ▸ hi : i < L.length)]
    rw [cl_eq]
    by_cases c0 : i ≤ k
    · rw [if_pos c0]
      have hlt : i < (cls Y d 0).toList.length := by omega
      have : L[i]'(hlen ▸ hi) = (cls Y d 0).toList[i] := List.getElem_append_left hlt
      rw [this]
      exact (mem_cls.1 (mem_toList.1 (List.getElem_mem hlt))).2
    · rw [if_neg c0]
      have hge : (cls Y d 0).toList.length ≤ i := by omega
      by_cases c1 : i ≤ 2 * k
      · rw [if_pos c1]
        have hlt : i - (cls Y d 0).toList.length < (cls Y d 1).toList.length := by omega
        have : L[i]'(hlen ▸ hi) = (cls Y d 1).toList[i - (cls Y d 0).toList.length] := by
          simp only [hL]; rw [List.getElem_append_right hge, List.getElem_append_left hlt]
        rw [this]
        exact (mem_cls.1 (mem_toList.1 (List.getElem_mem hlt))).2
      · rw [if_neg c1]
        have hge' : (cls Y d 1).toList.length ≤ i - (cls Y d 0).toList.length := by omega
        have hlt : i - (cls Y d 0).toList.length - (cls Y d 1).toList.length < (cls Y d 2).toList.length := by
          omega
        have : L[i]'(hlen ▸ hi) =
            (cls Y d 2).toList[i - (cls Y d 0).toList.length - (cls Y d 1).toList.length] := by
          simp only [hL]; rw [List.getElem_append_right hge, List.getElem_append_right hge']
        rw [this]
        exact (mem_cls.1 (mem_toList.1 (List.getElem_mem hlt))).2

/-- move `x` to position `p` of its class; other positions change only if they held `x` -/
theorem Lay.bring {f : ℕ → α} (h : Lay Y k d f) {p : ℕ} (hp : p < 3 * k + 1) {x : α} (hx : x ∈ Y)
    (hc : d x = cl k p) :
    ∃ f', Lay Y k d f' ∧ f' p = x ∧ ∀ q, q ≠ p → f q ≠ x → f' q = f q := by
  obtain ⟨i, hi, rfl⟩ := h.surj x hx
  have hs : ∀ q < 3 * k + 1, Equiv.swap p i q < 3 * k + 1 := fun q hq => by
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  refine ⟨fun q => f (Equiv.swap p i q), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha b hb e
    exact (Equiv.swap p i).injective (h.inj _ (hs a ha) _ (hs b hb) e)
  · exact fun a ha => h.mem _ (hs a ha)
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := h.surj y hy
    exact ⟨Equiv.swap p i j, hs j hj, by rw [Equiv.swap_apply_self]⟩
  · intro q hq
    have hci := h.col i hi
    have hcq := h.col q hq
    have hcp := h.col p hp
    rw [Equiv.swap_apply_def]
    split_ifs with e1 e2
    · rw [e1, hc]
    · rw [e2, hcp, ← hc, hci]
    · exact hcq
  · dsimp only; rw [Equiv.swap_apply_left]
  · intro q hq hqi
    dsimp only
    rw [Equiv.swap_apply_of_ne_of_ne hq (fun e => hqi (by rw [e]))]

theorem ren : ∀ a < 3, ∀ b < 3, ∀ c < 3, b ≠ a →
    (((if c = a then 0 else if c = b then 1 else 2) = 0 ↔ c = a) ∧
     ((if c = a then 0 else if c = b then 1 else 2) = 1 ↔ c = b) ∧
     ((if c = a then 0 else if c = b then 1 else 2) = 2 ↔ c = 3 - a - b)) := by
  intro a ha b hb c hc hab
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  all_goals obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  all_goals simp at hab ⊢

/-- **Layout.** -/
theorem rooted_of_noCex.{u} {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (H : ∀ a < 3, ∀ b < 3, ∀ c < 3, b ≤ c → Fits k a b c →
      NoCex.{u} k (st k a) (q3 k a b) (q4 k a b c)) (α : Type u) : RootedFour α k := by
  intro F Y Z x2 x3 x4 h23 h24 h34 hZY hZ hb hst
  by_contra hno
  push Not at hno
  have hno : ∀ z ∈ Z, ¬ ∃ d, Equit F (Y.erase z) 3 k d := fun z hz ⟨d, hd⟩ => hno z hz d hd
  obtain ⟨d, n0, hd⟩ := hst
  obtain ⟨z, hz⟩ := hZ
  have hzY := hZY hz
  -- a vertex of `Z` in the big class can be deleted
  have hz0 : d z ≠ n0 := by
    intro e
    refine hno z hz ⟨d, fun v hv => hd.lt v (mem_of_mem_erase hv), fun a ha b hb =>
      hd.prop a (mem_of_mem_erase ha) b (mem_of_mem_erase hb), fun i hi => ?_⟩
    have a1 : cls (Y.erase z) d i = (cls Y d i).erase z := by
      ext v; simp only [mem_cls, mem_erase]; tauto
    rw [a1]
    have a2 := hd.card i hi
    by_cases hi0 : i = n0
    · rw [card_erase_of_mem (mem_cls.2 ⟨hzY, e.trans hi0.symm⟩), a2, if_pos hi0]; omega
    · rw [erase_eq_of_notMem (fun h => hi0 ((mem_cls.1 h).2.symm.trans e)), a2, if_neg hi0, add_zero]
  -- rename the classes
  set d' : α → ℕ := fun v => if d v = n0 then 0 else if d v = d z then 1 else 2 with hd'
  have hdz := hd.lt z hzY
  have hn0 := hd.hn
  have cc : ∀ i j, i < 3 → (∀ v ∈ Y, d' v = j ↔ d v = i) → (cls Y d' j).card = k + if i = n0 then 1 else 0 := by
    intro i j hi h
    rw [← hd.card i hi]; congr 1; ext v
    rw [mem_cls, mem_cls]
    exact and_congr_right fun hv => h v hv
  have c0 : (cls Y d' 0).card = k + 1 := by
    rw [cc n0 0 hn0, if_pos rfl]
    exact fun v hv => (ren n0 hn0 (d z) hdz (d v) (hd.lt v hv) hz0).1
  have c1 : (cls Y d' 1).card = k := by
    rw [cc (d z) 1 hdz, if_neg hz0, add_zero]
    exact fun v hv => (ren n0 hn0 (d z) hdz (d v) (hd.lt v hv) hz0).2.1
  have c2 : (cls Y d' 2).card = k := by
    rw [cc (3 - n0 - d z) 2 (by omega), if_neg (by omega), add_zero]
    exact fun v hv => (ren n0 hn0 (d z) hdz (d v) (hd.lt v hv) hz0).2.2
  have d3 : ∀ v ∈ Y, d' v < 3 := fun v _ => by rw [hd']; dsimp only; split_ifs <;> omega
  have prop' : ∀ a ∈ Y, ∀ b ∈ Y, d' a = d' b → ¬ F.Adj a b := by
    intro a ha b hb e hab
    refine hd.prop a ha b hb hab ?_
    have := hd.lt a ha; have := hd.lt b hb
    rw [hd'] at e; dsimp only at e
    split_ifs at e <;> omega
  have dz1 : d' z = 1 := by rw [hd']; dsimp only; rw [if_neg hz0, if_pos rfl]
  have hY : Y.card = 3 * k + 1 := by
    rw [card_eq_sum_card_fiberwise (f := d') (t := range 3) fun v hv => mem_coe.2 (mem_range.2 (d3 v hv)),
      sum_range_succ, sum_range_succ, sum_range_one]
    change (cls Y d' 0).card + (cls Y d' 1).card + (cls Y d' 2).card = _
    omega
  clear_value d'
  clear cc hd' hz0 hdz hn0 hd
  -- three labels inside `Y`
  have lab : ∃ y2 ∈ Y, ∃ y3 ∈ Y, ∃ y4 ∈ Y, y2 ≠ y3 ∧ y2 ≠ y4 ∧ y3 ≠ y4 ∧
      ∀ v ∈ Y, bd4 x2 x3 x4 v ≤ bd4 y2 y3 y4 v := by
    have pick : ∀ a b : α, ∃ y ∈ Y, y ≠ a ∧ y ≠ b := by
      intro a b
      have h1 : 0 < ((Y.erase a).erase b).card := by
        have := pred_card_le_card_erase (s := Y.erase a) (a := b)
        have := pred_card_le_card_erase (s := Y) (a := a)
        omega
      obtain ⟨y, hy⟩ := card_pos.1 h1
      exact ⟨y, mem_of_mem_erase (mem_of_mem_erase hy), (mem_erase.1 (mem_of_mem_erase hy)).1, (mem_erase.1 hy).1⟩
    have s2 : ∃ y2 ∈ Y, y2 ≠ x3 ∧ y2 ≠ x4 ∧ ∀ v ∈ Y, bd4 x2 x3 x4 v ≤ bd4 y2 x3 x4 v := by
      by_cases h : x2 ∈ Y
      · exact ⟨x2, h, h23, h24, fun v _ => le_rfl⟩
      · obtain ⟨y, hy, a, b⟩ := pick x3 x4
        refine ⟨y, hy, a, b, fun v hv => ?_⟩
        unfold bd4; rw [if_neg (fun e : v = x2 => h (e ▸ hv))]; split_ifs <;> omega
    obtain ⟨y2, m2, a1, a2, a3⟩ := s2
    have s3 : ∃ y3 ∈ Y, y3 ≠ y2 ∧ y3 ≠ x4 ∧ ∀ v ∈ Y, bd4 y2 x3 x4 v ≤ bd4 y2 y3 x4 v := by
      by_cases h : x3 ∈ Y
      · exact ⟨x3, h, a1.symm, h34, fun v _ => le_rfl⟩
      · obtain ⟨y, hy, a, b⟩ := pick y2 x4
        refine ⟨y, hy, a, b, fun v hv => ?_⟩
        have hv3 : v ≠ x3 := fun e => h (e ▸ hv)
        unfold bd4; split_ifs <;> first | omega | tauto
    obtain ⟨y3, m3, b1, b2, b3⟩ := s3
    have s4 : ∃ y4 ∈ Y, y4 ≠ y2 ∧ y4 ≠ y3 ∧ ∀ v ∈ Y, bd4 y2 y3 x4 v ≤ bd4 y2 y3 y4 v := by
      by_cases h : x4 ∈ Y
      · exact ⟨x4, h, a2.symm, b2.symm, fun v _ => le_rfl⟩
      · obtain ⟨y, hy, a, b⟩ := pick y2 y3
        refine ⟨y, hy, a, b, fun v hv => ?_⟩
        have hv3 : v ≠ x4 := fun e => h (e ▸ hv)
        unfold bd4; split_ifs <;> first | omega | tauto
    obtain ⟨y4, m4, e1, e2, e3⟩ := s4
    exact ⟨y2, m2, y3, m3, y4, m4, b1.symm, e1.symm, e2.symm,
      fun v hv => (a3 v hv).trans ((b3 v hv).trans (e3 v hv))⟩
  -- the main part, with the classes of `x3, x4` in order
  have main : ∀ y2 ∈ Y, ∀ y3 ∈ Y, ∀ y4 ∈ Y, y2 ≠ y3 → y2 ≠ y4 → y3 ≠ y4 →
      (∀ v ∈ Y, bd4 x2 x3 x4 v ≤ bd4 y2 y3 y4 v) → d' y3 ≤ d' y4 → False := by
    intro y2 m2 y3 m3 y4 m4 n23 n24 n34 hle hord
    have l2 := d3 y2 m2; have l3 := d3 y3 m3; have l4 := d3 y4 m4
    have fits : Fits k (d' y2) (d' y3) (d' y4) := by
      intro j hj
      have h1 : (({y2, y3, y4} : Finset α).filter fun v => d' v = j).card ≤ (cls Y d' j).card :=
        card_le_card (filter_subset_filter _ (by
          intro v hv; rw [mem_insert, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption))
      have h2 : (cls Y d' j).card = k + if j = 0 then 1 else 0 := by
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        · exact c0
        · exact c1
        · exact c2
      rw [h2, card_filter, sum_insert (by simp [n23, n24]), sum_insert (by simp [n34]), sum_singleton] at h1
      omega
    haveI : Nonempty α := ⟨y2⟩
    obtain ⟨f0, L0⟩ := exists_lay d3 c0 c1 c2
    have pos : st k (d' y2) < 3 * k + 1 ∧ q3 k (d' y2) (d' y3) < 3 * k + 1 ∧
        q4 k (d' y2) (d' y3) (d' y4) < 3 * k + 1 ∧ d' y2 = cl k (st k (d' y2)) ∧
        d' y3 = cl k (q3 k (d' y2) (d' y3)) ∧ d' y4 = cl k (q4 k (d' y2) (d' y3) (d' y4)) ∧
        q3 k (d' y2) (d' y3) ≠ st k (d' y2) ∧ q4 k (d' y2) (d' y3) (d' y4) ≠ st k (d' y2) ∧
        q4 k (d' y2) (d' y3) (d' y4) ≠ q3 k (d' y2) (d' y3) := by
      have f0 := fits 0 (by omega); have f1 := fits 1 (by omega); have f2 := fits 2 (by omega)
      clear fits
      generalize d' y2 = a at *; generalize d' y3 = b at *; generalize d' y4 = c at *
      rw [cl_eq, cl_eq, cl_eq]
      unfold q3 q4 st
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      all_goals simp at f0 f1 f2 ⊢
      all_goals first | omega | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega) | (split_ifs <;> omega)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := pos
    have hbad := H (d' y2) l2 (d' y3) l3 (d' y4) l4 hord fits
    revert hbad
    generalize st k (d' y2) = p2 at *
    generalize q3 k (d' y2) (d' y3) = p3 at *
    generalize q4 k (d' y2) (d' y3) (d' y4) = p4 at *
    intro hbad
    obtain ⟨f1, L1, u1, _⟩ := L0.bring g1 m2 g4
    obtain ⟨f2, L2, v2, v3⟩ := L1.bring g2 m3 g5
    have w1 : f2 p2 = y2 := (v3 p2 g7.symm (by rw [u1]; exact n23)).trans u1
    obtain ⟨f, L, r1, r2⟩ := L2.bring g3 m4 g6
    have s1 : f p2 = y2 := (r2 p2 g8.symm (by rw [w1]; exact n24)).trans w1
    have s2 : f p3 = y3 := (r2 p3 g9.symm (by rw [v2]; exact n34)).trans v2
    refine hbad α F Y Z f ⟨by omega, L.inj, L.mem, L.surj, fun i hi j hj e =>
      prop' _ (L.mem i hi) _ (L.mem j hj) (by rw [L.col i hi, L.col j hj, e]), fun i hi => ?_, ?_, hno⟩
    · refine (hb _ (L.mem i hi)).trans ((hle _ (L.mem i hi)).trans ?_)
      have e2 : f i = y2 ↔ i = p2 := ⟨fun e => L.inj i hi p2 g1 (e.trans s1.symm), fun e => by rw [e, s1]⟩
      have e3 : f i = y3 ↔ i = p3 := ⟨fun e => L.inj i hi p3 g2 (e.trans s2.symm), fun e => by rw [e, s2]⟩
      have e4 : f i = y4 ↔ i = p4 := ⟨fun e => L.inj i hi p4 g3 (e.trans r1.symm), fun e => by rw [e, r1]⟩
      rw [bp_eq, bd4]
      simp only [e2, e3, e4]
      exact le_rfl
    · obtain ⟨i, hi, e⟩ := L.surj z hzY
      have h1 : cl k i = 1 := by rw [← L.col i hi, e, dz1]
      rw [cl_eq] at h1
      have t1 : ¬ i ≤ k := fun t => by rw [if_pos t] at h1; omega
      have t2 : i ≤ 2 * k := by by_contra t; rw [if_neg t1, if_neg t] at h1; omega
      exact ⟨i - (k + 1), by omega, by rw [show k + 1 + (i - (k + 1)) = i by omega, e]; exact hz⟩
  obtain ⟨y2, m2, y3, m3, y4, m4, n23, n24, n34, hle⟩ := lab
  rcases le_total (d' y3) (d' y4) with h | h
  · exact main y2 m2 y3 m3 y4 m4 n23 n24 n34 hle h
  · refine main y2 m2 y4 m4 y3 m3 n24 n23 n34.symm (fun v hv => (hle v hv).trans (le_of_eq ?_)) h
    unfold bd4; simp only [or_comm]

end CliqueFactors.Cert

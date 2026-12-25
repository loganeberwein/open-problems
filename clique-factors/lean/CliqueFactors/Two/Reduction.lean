import CliqueFactors.Two.Final

/-!
# Theorem R for `m = 4`: the conjecture follows from its rooted form

`RootedFour α k` is the rooted statement for `m = 4` and class size `k`. `fourHigh` deduces the
complement form of `BKT(k, 4)` from it, for every `k`; `bkt_four_of_rooted` is the graph statement.
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {α : Type*} {F : SimpleGraph α} {W T S : Finset α} {k : ℕ}

/-- degree bounds in the rooted form: `5, 4, 4`, then `3` -/
noncomputable def bd4 (x2 x3 x4 v : α) : ℕ := if v = x2 then 5 else if v = x3 ∨ v = x4 then 4 else 3

/-- **The rooted statement, `m = 4`.** `Y` carries a proper 3-colouring with class sizes
`k + 1, k, k`; `Z` is a nonempty set of vertices; a vertex outside `Z` has one degree less than its
bound. Then some `z ∈ Z` can be deleted so that the rest is equitably 3-colourable. -/
def RootedFour (α : Type*) (k : ℕ) : Prop :=
  ∀ (F : SimpleGraph α) (Y Z : Finset α) (x2 x3 x4 : α), x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
    Z ⊆ Y → Z.Nonempty →
    (∀ v ∈ Y, deg F Y v + (if v ∈ Z then 0 else 1) ≤ bd4 x2 x3 x4 v) →
    (∃ d n0, Over F Y 3 k n0 d) →
    ∃ z ∈ Z, ∃ d, Equit F (Y.erase z) 3 k d

/-- put one more vertex into a class in which it has no neighbour -/
theorem insert_at {Y : Finset α} {q n : ℕ} {d : α → ℕ} {z : α} (hd : Equit F Y q k d) (hz : z ∉ Y)
    (hn : n < q) (hnz : ∀ w ∈ Y, d w = n → ¬ F.Adj z w) :
    Over F (insert z Y) q k n (Function.update d z n) := by
  have dz : Function.update d z n z = n := Function.update_self _ _ _
  have dn : ∀ v ∈ Y, Function.update d z n v = d v := fun v hv =>
    Function.update_of_ne (fun e : v = z => hz (e ▸ hv)) _ _
  refine ⟨?_, ?_, hn, ?_⟩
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

/-- exchange `z` with its only neighbour `c` in the class of `c` -/
theorem swap_unique {Y : Finset α} {q : ℕ} {d : α → ℕ} {z c : α} (hd : Equit F Y q k d) (hz : z ∉ Y)
    (hc : c ∈ Y) (hu : ∀ w ∈ Y, d w = d c → F.Adj z w → w = c) :
    ∃ d', Equit F ((insert z Y).erase c) q k d' := by
  have hzc : z ≠ c := fun e => hz (e ▸ hc)
  set d' := Function.update d z (d c) with hd'
  have dz : d' z = d c := Function.update_self _ _ _
  have dn : ∀ v ∈ Y, d' v = d v := fun v hv =>
    Function.update_of_ne (fun e : v = z => hz (e ▸ hv)) _ _
  refine ⟨d', ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.1 (mem_of_mem_erase hv) with rfl | hv
    · rw [dz]; exact hd.1 c hc
    · rw [dn v hv]; exact hd.1 v hv
  · intro a ha b hb hab
    obtain ⟨hac, ha⟩ := mem_erase.1 ha
    obtain ⟨hbc, hb⟩ := mem_erase.1 hb
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab.ne
    · rw [ha', dz, dn b hb']; exact fun e => hbc (hu b hb' e.symm (ha' ▸ hab))
    · rw [hb', dz, dn a ha']; exact fun e => hac (hu a ha' e (hb' ▸ hab.symm))
    · rw [dn a ha', dn b hb']; exact hd.2.1 a ha' b hb' hab
  · intro i hi
    have h0 := hd.2.2 i hi
    by_cases h : i = d c
    · have e : cls ((insert z Y).erase c) d' i = insert z ((cls Y d i).erase c) := by
        ext v
        simp only [mem_cls, mem_erase, mem_insert]
        constructor
        · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
          · exact Or.inl h2
          · exact Or.inr ⟨h1, h2, by rw [← dn v h2]; exact h3⟩
        · rintro (h2 | ⟨h1, h2, h3⟩)
          · rw [h2, dz]; exact ⟨⟨hzc, Or.inl rfl⟩, h.symm⟩
          · exact ⟨⟨h1, Or.inr h2⟩, by rw [dn v h2]; exact h3⟩
      rw [e, card_insert_of_notMem fun hh => hz (mem_cls.1 (mem_of_mem_erase hh)).1,
        card_erase_add_one (mem_cls.2 ⟨hc, h.symm⟩), h0]
    · have e : cls ((insert z Y).erase c) d' i = cls Y d i := by
        ext v
        simp only [mem_cls, mem_erase, mem_insert]
        constructor
        · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
          · rw [h2, dz] at h3; exact absurd h3.symm h
          · exact ⟨h2, by rw [← dn v h2]; exact h3⟩
        · rintro ⟨h2, h3⟩
          exact ⟨⟨fun e => h (by rw [← h3, e]), Or.inr h2⟩, by rw [dn v h2]; exact h3⟩
      rw [e, h0]

/-- `W ∖ (T ∪ {z})` has an equitable 3-colouring -/
def Q3 (F : SimpleGraph α) (W T : Finset α) (k : ℕ) (z : α) : Prop := ∃ d, Equit F (W \ insert z T) 3 k d

/-- one step of the insertion: `z` finds a free class, or it can be exchanged with any vertex that
is its only neighbour in a class -/
theorem ins_step {z : α} (hzW : z ∈ W) (hzT : z ∉ T) (hQ : Q3 F W T k z)
    (hnb : ∃ t ∈ T, F.Adj z t) (hTW : T ⊆ W) :
    (∃ d n0, Over F (W \ T) 3 k n0 d) ∨
      ∃ (c : ℕ → α) (n : ℕ → ℕ), n 0 + n 1 + n 2 + 1 ≤ deg F W z ∧ (∀ i < 3, 1 ≤ n i) ∧
        ∀ i < 3, n i = 1 → c i ∈ W ∧ c i ∉ T ∧ c i ≠ z ∧ Q3 F W T k (c i) ∧
          ∀ j < 3, n j = 1 → c i = c j → i = j := by
  obtain ⟨d, hd⟩ := hQ
  set Y := W \ insert z T with hY
  have hzY : z ∉ Y := fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _)
  have hins : insert z Y = W \ T := by
    ext v
    simp only [hY, mem_insert, mem_sdiff, not_or]
    constructor
    · rintro (rfl | ⟨h1, _, h2⟩)
      · exact ⟨hzW, hzT⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases e : v = z
      · exact Or.inl e
      · exact Or.inr ⟨h1, e, h2⟩
  by_cases hfree : ∃ n < 3, ∀ w ∈ Y, d w = n → ¬ F.Adj z w
  · obtain ⟨n, hn, h⟩ := hfree
    exact Or.inl ⟨_, n, hins ▸ insert_at hd hzY hn h⟩
  right
  push Not at hfree
  have hdeg : deg F Y z < deg F W z := by
    obtain ⟨t, ht, hzt⟩ := hnb
    refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ sdiff_subset)).2
      ⟨t, mem_filter.2 ⟨hTW ht, hzt⟩, fun h => ?_⟩)
    exact (mem_sdiff.1 (mem_filter.1 h).1).2 (mem_insert_of_mem ht)
  have hsum : deg F Y z = ∑ j ∈ range 3, ((cls Y d j).filter (F.Adj z)).card := deg_eq_sum hd.1 z
  rw [sum_range_succ, sum_range_succ, sum_range_one] at hsum
  have hc : ∀ i, ∃ c, ((cls Y d i).filter (F.Adj z)).card = 1 → (cls Y d i).filter (F.Adj z) = {c} :=
    fun i => by
      by_cases h : ((cls Y d i).filter (F.Adj z)).card = 1
      · obtain ⟨c, hc⟩ := card_eq_one.1 h; exact ⟨c, fun _ => hc⟩
      · exact ⟨z, fun h' => absurd h' h⟩
  choose c hc using hc
  refine ⟨c, fun i => ((cls Y d i).filter (F.Adj z)).card, by beta_reduce; omega, fun i hi => ?_, fun i hi h1 => ?_⟩
  · obtain ⟨w, hw, hdw, hzw⟩ := hfree i hi
    exact card_pos.2 ⟨w, mem_filter.2 ⟨mem_cls.2 ⟨hw, hdw⟩, hzw⟩⟩
  · have hm := hc i h1
    have hci : c i ∈ (cls Y d i).filter (F.Adj z) := hm ▸ mem_singleton_self _
    obtain ⟨h2, h3⟩ := mem_filter.1 hci
    obtain ⟨h4, h5⟩ := mem_cls.1 h2
    obtain ⟨h6, h7⟩ := mem_sdiff.1 h4
    rw [mem_insert, not_or] at h7
    refine ⟨h6, h7.2, h7.1, ?_, fun j hj hj1 e => ?_⟩
    · obtain ⟨d', hd'⟩ := swap_unique hd hzY h4 fun w hw hdw hzw => by
        have : w ∈ (cls Y d i).filter (F.Adj z) := mem_filter.2 ⟨mem_cls.2 ⟨hw, hdw.trans h5⟩, hzw⟩
        rw [hm] at this; exact mem_singleton.1 this
      refine ⟨d', ?_⟩
      rwa [show W \ insert (c i) T = (insert z Y).erase (c i) by
        rw [hins]; ext v; simp only [mem_sdiff, mem_insert, mem_erase]; tauto]
    · have hcj : c j ∈ (cls Y d j).filter (F.Adj z) := hc j hj1 ▸ mem_singleton_self _
      rw [← h5, e]; exact (mem_cls.1 (mem_filter.1 hcj).1).2

section
variable {u x2 x3 x4 : α}

/-- all four bounds -/
noncomputable def bd6 (u x2 x3 x4 v : α) : ℕ := if v = u then 6 else bd4 x2 x3 x4 v

/-- **Insertion lemma, `m = 4`.** -/
theorem insertion (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (hb : ∀ v ∈ W, deg F W v ≤ bd6 u x2 x3 x4 v) (hTW : T ⊆ W) (huT : u ∈ T)
    (hTk : T.card + 1 = k) (hTi : ∀ a ∈ T, ∀ b ∈ T, ¬ F.Adj a b)
    (hno : ¬ ∃ c, Equit F W 4 k c) {z : α} (hzW : z ∈ W) (hzT : z ∉ T) (hQ : Q3 F W T k z) :
    ∃ d n0, Over F (W \ T) 3 k n0 d := by
  -- every candidate has a neighbour in `T`
  have hnb : ∀ v ∈ W, v ∉ T → Q3 F W T k v → ∃ t ∈ T, F.Adj v t := by
    intro v hv hvT hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨d, hd⟩ := hQ
    refine hno (equit_of_class (K := insert v T) (Y := W \ insert v T) (by omega) (fun w => ?_)
      (fun w hw hw' => (mem_sdiff.1 hw').2 hw) ?_ (by rw [card_insert_of_notMem hvT, hTk]) hd)
    · rw [mem_sdiff]
      constructor
      · rintro (h | h)
        · exact h.1
        · rcases mem_insert.1 h with h | h
          · exact h ▸ hv
          · exact hTW h
      · intro h; by_cases h' : w ∈ insert v T
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    · intro a ha b hb hab
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · exact hab.ne (ha'.trans hb'.symm)
      · exact hcon b hb' (ha' ▸ hab)
      · exact hcon a ha' (hb' ▸ hab.symm)
      · exact hTi a ha' b hb' hab
  have nu : ∀ v, v ∉ T → v ≠ u := fun v hv e => hv (e ▸ huT)
  -- normal vertices
  have h0 : ∀ v ∈ W, v ∉ T → Q3 F W T k v → v ≠ x2 → v ≠ x3 → v ≠ x4 →
      ∃ d n0, Over F (W \ T) 3 k n0 d := by
    intro v hv hvT hQ a2 a3 a4
    rcases ins_step hv hvT hQ (hnb v hv hvT hQ) hTW with h | ⟨c, n, h1, h2, _⟩
    · exact h
    have := hb v hv
    rw [bd6, if_neg (nu v hvT), bd4, if_neg a2, if_neg (fun e => e.elim a3 a4)] at this
    have := h2 0 (by omega); have := h2 1 (by omega); have := h2 2 (by omega)
    omega
  -- `x3` and `x4`
  have h1 : ∀ v ∈ W, v ∉ T → Q3 F W T k v → v ≠ x2 → ∃ d n0, Over F (W \ T) 3 k n0 d := by
    intro v hv hvT hQ a2
    by_cases hv' : v = x3 ∨ v = x4
    swap
    · exact h0 v hv hvT hQ a2 (fun e => hv' (Or.inl e)) (fun e => hv' (Or.inr e))
    rcases ins_step hv hvT hQ (hnb v hv hvT hQ) hTW with h | ⟨c, n, h1, h2, h3⟩
    · exact h
    have := hb v hv
    rw [bd6, if_neg (nu v hvT), bd4, if_neg a2, if_pos hv'] at this
    have b0 := h2 0 (by omega); have b1 := h2 1 (by omega); have b2 := h2 2 (by omega)
    have e0 : n 0 = 1 := by omega
    have e1 : n 1 = 1 := by omega
    have e2 : n 2 = 1 := by omega
    obtain ⟨p1, p2, p3, p4, p5⟩ := h3 0 (by omega) e0
    obtain ⟨q1, q2, q3, q4, q5⟩ := h3 1 (by omega) e1
    obtain ⟨r1, r2, r3, r4, _⟩ := h3 2 (by omega) e2
    have n01 : c 0 ≠ c 1 := fun e => absurd (p5 1 (by omega) e1 e) (by omega)
    have n02 : c 0 ≠ c 2 := fun e => absurd (p5 2 (by omega) e2 e) (by omega)
    have n12 : c 1 ≠ c 2 := fun e => absurd (q5 2 (by omega) e2 e) (by omega)
    by_cases g0 : c 0 ≠ x2 ∧ c 0 ≠ x3 ∧ c 0 ≠ x4
    · exact h0 _ p1 p2 p4 g0.1 g0.2.1 g0.2.2
    by_cases g1 : c 1 ≠ x2 ∧ c 1 ≠ x3 ∧ c 1 ≠ x4
    · exact h0 _ q1 q2 q4 g1.1 g1.2.1 g1.2.2
    by_cases g2 : c 2 ≠ x2 ∧ c 2 ≠ x3 ∧ c 2 ≠ x4
    · exact h0 _ r1 r2 r4 g2.1 g2.2.1 g2.2.2
    exfalso
    obtain ⟨b, hb⟩ : ∃ b, ∀ w, w ≠ v → ¬ (w ≠ x2 ∧ w ≠ x3 ∧ w ≠ x4) → w = x2 ∨ w = b := by
      rcases hv' with e | e
      · refine ⟨x4, fun w h h' => ?_⟩
        by_cases a : w = x2
        · exact Or.inl a
        by_cases b : w = x4
        · exact Or.inr b
        exact absurd ⟨a, fun c => h (c.trans e.symm), b⟩ h'
      · refine ⟨x3, fun w h h' => ?_⟩
        by_cases a : w = x2
        · exact Or.inl a
        by_cases b : w = x3
        · exact Or.inr b
        exact absurd ⟨a, b, fun c => h (c.trans e.symm)⟩ h'
    rcases hb _ p3 g0 with a | a <;> rcases hb _ q3 g1 with a' | a' <;>
      rcases hb _ r3 g2 with a'' | a''
    all_goals first
      | exact n01 (a.trans a'.symm)
      | exact n02 (a.trans a''.symm)
      | exact n12 (a'.trans a''.symm)
  by_cases hz : z = x2
  swap
  · exact h1 z hzW hzT hQ hz
  rcases ins_step hzW hzT hQ (hnb z hzW hzT hQ) hTW with h | ⟨c, n, g1, g2, g3⟩
  · exact h
  have := hb z hzW
  rw [bd6, if_neg (nu z hzT), bd4, if_pos hz] at this
  have b0 := g2 0 (by omega); have b1 := g2 1 (by omega); have b2 := g2 2 (by omega)
  obtain ⟨i, hi, e⟩ : ∃ i < 3, n i = 1 := by
    by_cases e0 : n 0 = 1
    · exact ⟨0, by omega, e0⟩
    · exact ⟨1, by omega, by omega⟩
  obtain ⟨p1, p2, p3, p4, _⟩ := g3 i hi e
  exact h1 _ p1 p2 p4 (hz ▸ p3)

/-- a root that does not dominate: apply the rooted statement -/
theorem use_rooted (hR : RootedFour α k) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (hb : ∀ v ∈ W, deg F W v ≤ bd6 u x2 x3 x4 v) (hSW : S ⊆ W) (huS : u ∈ S)
    (hSk : S.card + 1 = k) (hSi : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b)
    (hst : ∃ d n0, Over F (W \ S) 3 k n0 d) (hy : ∃ y ∈ W, y ∉ S ∧ ∀ s ∈ S, ¬ F.Adj y s) :
    ∃ c, Equit F W 4 k c := by
  obtain ⟨y, hyW, hyS, hyn⟩ := hy
  obtain ⟨z, hz, d, hd⟩ := hR F (W \ S) ((W \ S).filter fun v => ∀ s ∈ S, ¬ F.Adj v s) x2 x3 x4 h23 h24
    h34 (filter_subset _ _) ⟨y, mem_filter.2 ⟨mem_sdiff.2 ⟨hyW, hyS⟩, hyn⟩⟩ (fun v hv => by
      obtain ⟨hvW, hvS⟩ := mem_sdiff.1 hv
      have h1 := hb v hvW
      rw [bd6, if_neg (fun e : v = u => hvS (e ▸ huS))] at h1
      have h2 : deg F (W \ S) v ≤ deg F W v := card_le_card (filter_subset_filter _ sdiff_subset)
      by_cases hvZ : v ∈ (W \ S).filter fun v => ∀ s ∈ S, ¬ F.Adj v s
      · rw [if_pos hvZ]; omega
      · rw [if_neg hvZ]
        rw [mem_filter, not_and] at hvZ
        have := hvZ hv
        push Not at this
        obtain ⟨s, hs, hvs⟩ := this
        have : deg F (W \ S) v < deg F W v := by
          refine card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ sdiff_subset)).2
            ⟨s, mem_filter.2 ⟨hSW hs, hvs⟩, fun h => ?_⟩)
          exact (mem_sdiff.1 (mem_filter.1 h).1).2 hs
        omega) hst
  obtain ⟨hzWS, hzn⟩ := mem_filter.1 hz
  obtain ⟨hzW, hzS⟩ := mem_sdiff.1 hzWS
  refine equit_of_class (K := insert z S) (Y := (W \ S).erase z) (by omega) (fun w => ?_)
    (fun w hw hw' => ?_) ?_ (by rw [card_insert_of_notMem hzS, hSk]) hd
  · rw [mem_erase, mem_sdiff, mem_insert]
    constructor
    · rintro (h | h | h)
      · exact h.2.1
      · exact h ▸ hzW
      · exact hSW h
    · intro h; by_cases h1 : w = z
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : w ∈ S
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨h1, h, h2⟩
  · obtain ⟨h1, h2⟩ := mem_erase.1 hw'
    rcases mem_insert.1 hw with h | h
    · exact h1 h
    · exact (mem_sdiff.1 h2).2 h
  · intro a ha b hb hab
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · exact hab.ne (ha'.trans hb'.symm)
    · exact hzn b hb' (ha' ▸ hab)
    · exact hzn a ha' (hb' ▸ hab.symm)
    · exact hSi a ha' b hb' hab

/-- `threeHigh` with bounds only inside `W` -/
theorem threeHigh' (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) (hW : W.card = k * 3)
    (hb : ∀ v ∈ W, deg F W v + 1 ≤ bd4 x2 x3 x4 v) : ∃ c, Equit F W 3 k c := by
  obtain ⟨F', hF'⟩ : ∃ F' : SimpleGraph α, ∀ a b, F'.Adj a b ↔ F.Adj a b ∧ a ∈ W ∧ b ∈ W :=
    ⟨⟨fun a b => F.Adj a b ∧ a ∈ W ∧ b ∈ W, ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩,
      ⟨fun a h => h.1.ne rfl⟩⟩, fun _ _ => Iff.rfl⟩
  have hin : ∀ v ∈ W, deg F' W v = deg F W v := fun v hv => by
    unfold deg; congr 1; ext w; rw [mem_filter, mem_filter, hF']
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hv, h.1⟩⟩
  have hb' : ∀ v, deg F' W v + 1 ≤ bd4 x2 x3 x4 v := fun v => by
    by_cases hv : v ∈ W
    · rw [hin v hv]; exact hb v hv
    · have : deg F' W v = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ h => hv ((hF' _ _).1 h).2.1)
      rw [this]; unfold bd4; split_ifs <;> omega
  obtain ⟨c, h1, h2, h3⟩ := threeHigh k F' W x2 x3 x4 h23 h24 h34 hW
    (by have := hb' x2; rw [bd4, if_pos rfl] at this; omega)
    (by have := hb' x3; rw [bd4, if_neg h23.symm, if_pos (Or.inl rfl)] at this; omega)
    (by have := hb' x4; rw [bd4, if_neg h24.symm, if_pos (Or.inr rfl)] at this; omega)
    (fun v _ a b c => by have := hb' v; rw [bd4, if_neg a, if_neg (by tauto)] at this; omega)
  exact ⟨c, h1, fun a ha b hb hab => h2 a ha b hb ((hF' _ _).2 ⟨hab, ha, hb⟩), h3⟩

/-- in a dominating root: a vertex `y ∉ E` outside `S` that sees only `w` in `S` -/
theorem find_y (hu2 : u ≠ x2) (hu3 : u ≠ x3) (hu4 : u ≠ x4) (h34 : x3 ≠ x4)
    (hW : W.card = k * 4) (hb : ∀ v ∈ W, deg F W v ≤ bd6 u x2 x3 x4 v) (hSW : S ⊆ W) (huS : u ∈ S)
    (hSk : S.card + 1 = k) (hSi : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) {w : α} (hw : w ∈ S) (hwu : w ≠ u)
    (E : Finset α) (h2 : x2 ∉ S.erase w)
    (hE : (if x3 ∈ S.erase w then 1 else 0) + (if x4 ∈ S.erase w then 1 else 0) + E.card ≤ 3) :
    ∃ y ∈ W, y ∉ S ∧ y ∉ E ∧ ∀ s ∈ S.erase w, ¬ F.Adj y s := by
  by_contra hcon
  push Not at hcon
  set R := (W \ S) \ E with hR
  have huSe : u ∈ S.erase w := mem_erase.2 ⟨hwu.symm, huS⟩
  have hRd : Disjoint R (S.erase w) := disjoint_left.2 fun v hv hv' =>
    (mem_sdiff.1 (mem_sdiff.1 hv).1).2 (mem_of_mem_erase hv')
  have hRW : R ∪ S.erase w ⊆ W := union_subset (sdiff_subset.trans sdiff_subset)
    ((erase_subset _ _).trans hSW)
  have d1 := dom_le (F := F) (W := R ∪ S.erase w) (S := S.erase w) subset_union_right
    (fun a ha b hb => hSi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    (fun y hy hyS => by
      have hyR := (mem_union.1 hy).resolve_right hyS
      obtain ⟨hyR, hyE⟩ := mem_sdiff.1 hyR
      obtain ⟨a, b⟩ := mem_sdiff.1 hyR
      exact hcon y a b hyE)
  rw [union_sdiff_cancel_right hRd] at d1
  have d2 : ∑ s ∈ S.erase w, deg F (R ∪ S.erase w) s ≤
      ∑ s ∈ S.erase w, (3 + (if s = u then 3 else 0) + (if s = x3 then 1 else 0) +
        if s = x4 then 1 else 0) := by
    refine sum_le_sum fun s hs => ?_
    have a1 : deg F (R ∪ S.erase w) s ≤ deg F W s := card_le_card (filter_subset_filter _ hRW)
    have a2 := hb s (hSW (mem_of_mem_erase hs))
    have a3 : s ≠ x2 := fun e => h2 (e ▸ hs)
    unfold bd6 bd4 at a2
    rw [if_neg a3] at a2
    by_cases e1 : s = u
    · rw [if_pos e1] at a2; rw [if_pos e1]; omega
    rw [if_neg e1] at a2
    by_cases e3 : s = x3
    · rw [if_pos (Or.inl e3)] at a2; rw [if_pos e3]; omega
    by_cases e4 : s = x4
    · rw [if_pos (Or.inr e4)] at a2; rw [if_pos e4]; omega
    · rw [if_neg (by tauto)] at a2; omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq',
    sum_ite_eq', sum_ite_eq', if_pos huSe, card_erase_of_mem hw] at d2
  have d3 : (W \ S).card - E.card ≤ R.card := le_card_sdiff _ _
  rw [card_sdiff_of_subset hSW, hW] at d3
  have := card_pos.2 ⟨u, huSe⟩
  rw [card_erase_of_mem hw] at this
  omega

/-- the edge deletion step: a root containing `u` -/
theorem start0 {x : α} {F' : SimpleGraph α} (hu : u ∈ W) (hx : x ∈ W) (hux : F.Adj u x)
    (hF' : ∀ a b, F.Adj a b → ¬ (s(a, b) = s(u, x)) → F'.Adj a b)
    (hc : ∃ c, Equit F' W 4 k c) (hno : ¬ ∃ c, Equit F W 4 k c) :
    ∃ S ⊆ W, u ∈ S ∧ x ∉ S ∧ S.card + 1 = k ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) ∧ Q3 F W S k x := by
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
  have indS : ∀ a ∈ K.erase x, ∀ b ∈ K.erase x, ¬ F.Adj a b := by
    intro a ha b hb hab
    obtain ⟨hax, ha⟩ := mem_erase.1 ha
    obtain ⟨hbx, hb⟩ := mem_erase.1 hb
    refine hc.2.1 a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 (hF' a b hab fun hs => ?_)
      ((mem_cls.1 ha).2.trans (mem_cls.1 hb).2.symm)
    rcases Sym2.eq_iff.1 hs with ⟨_, h⟩ | ⟨h, _⟩
    · exact hbx h
    · exact hax h
  obtain ⟨d, hd⟩ := equit_sdiff hc hi0
  refine ⟨K.erase x, (erase_subset _ _).trans (filter_subset _ _), huS, notMem_erase _ _,
    by rw [card_erase_add_one hxK]; exact hc.2.2 _ hi0, indS, d, ?_⟩
  rw [insert_erase hxK]
  refine ⟨hd.1, fun a ha b hb hab => hd.2.1 a ha b hb (hF' a b hab fun hs => ?_), hd.2.2⟩
  rcases Sym2.eq_iff.1 hs with ⟨_, h⟩ | ⟨h, _⟩
  · exact (mem_sdiff.1 hb).2 (h ▸ hxK)
  · exact (mem_sdiff.1 ha).2 (h ▸ hxK)

/-- weight of a root: `x2, x3, x4` count `3, 2, 1` -/
noncomputable def wt (x2 x3 x4 : α) (S : Finset α) : ℕ :=
  (if x2 ∈ S then 3 else 0) + (if x3 ∈ S then 2 else 0) + if x4 ∈ S then 1 else 0

/-- no root containing `u` carries a rooted colouring in a counterexample -/
theorem no_root (hR : RootedFour α k) (hu2 : u ≠ x2) (hu3 : u ≠ x3) (hu4 : u ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) (hW : W.card = k * 4)
    (hb : ∀ v ∈ W, deg F W v ≤ bd6 u x2 x3 x4 v) (hno : ¬ ∃ c, Equit F W 4 k c) :
    ∀ n, ∀ S ⊆ W, u ∈ S → S.card + 1 = k → (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) →
      (∃ d n0, Over F (W \ S) 3 k n0 d) → wt x2 x3 x4 S = n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro S hSW huS hSk hSi hst hSn
    have hdom : ∀ y ∈ W, y ∉ S → ∃ s ∈ S, F.Adj y s := by
      by_contra hcon
      push Not at hcon
      exact hno (use_rooted hR h23 h24 h34 hb hSW huS hSk hSi hst hcon)
    -- the exchange
    have ex : ∀ w ∈ S, w ≠ u → ∀ y ∈ W, y ∉ S → (∀ s ∈ S.erase w, ¬ F.Adj y s) →
        wt x2 x3 x4 (insert y (S.erase w)) < wt x2 x3 x4 S → False := by
      intro w hwS hwu y hyW hyS hyn hlt
      have hy' : y ∉ S.erase w := fun h => hyS (mem_of_mem_erase h)
      have hwy : w ≠ y := fun e => hyS (e ▸ hwS)
      have hS'W : insert y (S.erase w) ⊆ W := insert_subset hyW ((erase_subset _ _).trans hSW)
      have hS'k : (insert y (S.erase w)).card + 1 = k := by
        rw [card_insert_of_notMem hy', card_erase_add_one hwS, hSk]
      have hS'i : ∀ a ∈ insert y (S.erase w), ∀ b ∈ insert y (S.erase w), ¬ F.Adj a b := by
        intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact hab.ne (ha'.trans hb'.symm)
        · exact hyn b hb' (ha' ▸ hab)
        · exact hyn a ha' (hb' ▸ hab.symm)
        · exact hSi a (mem_of_mem_erase ha') b (mem_of_mem_erase hb') hab
      have huS' : u ∈ insert y (S.erase w) := mem_insert_of_mem (mem_erase.2 ⟨hwu.symm, huS⟩)
      have hset : W \ insert w (insert y (S.erase w)) = (W \ S).erase y := by
        ext v
        simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h3, h1, h4 h2⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, fun e => h3 (e ▸ hwS), h1, fun _ => h3⟩
      have hQ : Q3 F W (insert y (S.erase w)) k w := by
        unfold Q3
        rw [hset]
        refine threeHigh' h23 h24 h34 ?_ fun v hv => ?_
        · rw [card_erase_of_mem (mem_sdiff.2 ⟨hyW, hyS⟩), card_sdiff_of_subset hSW, hW]; omega
        · obtain ⟨hvW, hvS⟩ := mem_sdiff.1 (mem_of_mem_erase hv)
          have a1 := hb v hvW
          rw [bd6, if_neg (fun e : v = u => hvS (e ▸ huS))] at a1
          have a2 := deg_rest (y := y) hSW (hdom v hvW hvS)
          omega
      exact ihn _ (hSn ▸ hlt) _ hS'W huS' hS'k hS'i
        (insertion h23 h24 h34 hb hS'W huS' hS'k hS'i hno (hSW hwS)
          (by rw [mem_insert, mem_erase]; tauto) hQ) rfl
    have mem' : ∀ {w y v : α}, v ∈ insert y (S.erase w) ↔ v = y ∨ (v ≠ w ∧ v ∈ S) := fun {w y v} => by
      rw [mem_insert, mem_erase]
    by_cases j2 : x2 ∈ S
    · obtain ⟨y, hyW, hyS, _, hyn⟩ := find_y hu2 hu3 hu4 h34 hW hb hSW huS hSk hSi j2 hu2.symm ∅
        (notMem_erase _ _) (by rw [card_empty]; split_ifs <;> omega)
      refine ex x2 j2 hu2.symm y hyW hyS hyn ?_
      unfold wt
      simp only [mem', if_pos j2]
      have g2 : ¬ (x2 = y ∨ x2 ≠ x2 ∧ x2 ∈ S) := by rintro (e | e); exacts [hyS (e ▸ j2), e.1 rfl]
      rw [if_neg g2]
      by_cases e3 : x3 = y
      · have a4 : x4 ≠ y := fun e => h34 (e3.trans e.symm)
        have a3 : x3 ∉ S := fun h => hyS (e3 ▸ h)
        have a5 := h24.symm
        rw [if_pos (Or.inl e3), if_neg a3,
          if_congr (show (x4 = y ∨ x4 ≠ x2 ∧ x4 ∈ S) ↔ x4 ∈ S by tauto) rfl rfl]
        split_ifs <;> omega
      · have : (x3 = y ∨ x3 ≠ x2 ∧ x3 ∈ S) ↔ x3 ∈ S := by tauto
        rw [if_congr this rfl rfl]
        split_ifs <;> omega
    by_cases j3 : x3 ∈ S
    · obtain ⟨y, hyW, hyS, hyE, hyn⟩ := find_y hu2 hu3 hu4 h34 hW hb hSW huS hSk hSi j3 hu3.symm {x2}
        (fun h => j2 (mem_of_mem_erase h)) (by
          rw [card_singleton, if_neg (notMem_erase _ _)]; split_ifs <;> omega)
      refine ex x3 j3 hu3.symm y hyW hyS hyn ?_
      unfold wt
      simp only [mem', if_pos j3, if_neg j2]
      have g2 : ¬ (x2 = y ∨ x2 ≠ x3 ∧ x2 ∈ S) := by
        rintro (e | e); exacts [hyE (mem_singleton.2 e.symm), j2 e.2]
      have g3 : ¬ (x3 = y ∨ x3 ≠ x3 ∧ x3 ∈ S) := by rintro (e | e); exacts [hyS (e ▸ j3), e.1 rfl]
      rw [if_neg g2, if_neg g3]
      split_ifs <;> omega
    by_cases j4 : x4 ∈ S
    · obtain ⟨y, hyW, hyS, hyE, hyn⟩ := find_y hu2 hu3 hu4 h34 hW hb hSW huS hSk hSi j4 hu4.symm {x2, x3}
        (fun h => j2 (mem_of_mem_erase h)) (by
          have : ({x2, x3} : Finset α).card ≤ 2 := card_le_two
          rw [if_neg (notMem_erase _ _), if_neg (fun h => j3 (mem_of_mem_erase h))]; omega)
      refine ex x4 j4 hu4.symm y hyW hyS hyn ?_
      rw [mem_insert, mem_singleton, not_or] at hyE
      unfold wt
      simp only [mem', if_pos j4, if_neg j2, if_neg j3]
      have g2 : ¬ (x2 = y ∨ x2 ≠ x4 ∧ x2 ∈ S) := by rintro (e | e); exacts [hyE.1 e.symm, j2 e.2]
      have g3 : ¬ (x3 = y ∨ x3 ≠ x4 ∧ x3 ∈ S) := by rintro (e | e); exacts [hyE.2 e.symm, j3 e.2]
      have g4 : ¬ (x4 = y ∨ x4 ≠ x4 ∧ x4 ∈ S) := by rintro (e | e); exacts [hyS (e ▸ j4), e.1 rfl]
      rw [if_neg g2, if_neg g3, if_neg g4]
      omega
    -- only `u` is high in `S`: it cannot dominate
    have d1 := dom_le hSW hSi hdom
    have d2 := sum_deg_le (F := F) (W := W) (m := 4) (b := 6) huS hSk (fun s hs hsu => by
      have := hb s (hSW hs)
      rw [bd6, if_neg hsu, bd4, if_neg (fun e : s = x2 => j2 (e ▸ hs)),
        if_neg (fun e : s = x3 ∨ s = x4 => e.elim (fun e => j3 (e ▸ hs)) fun e => j4 (e ▸ hs))] at this
      omega) (by have := hb u (hSW huS); rwa [bd6, if_pos rfl] at this)
    rw [card_sdiff_of_subset hSW, hW] at d1
    have := card_pos.2 ⟨u, huS⟩
    omega

end

/-- **Theorem R, `m = 4`, complement form.** -/
theorem fourHigh (hR : RootedFour α k) (F : SimpleGraph α) (W : Finset α) (u x2 x3 x4 : α)
    (hu2 : u ≠ x2) (hu3 : u ≠ x3) (hu4 : u ≠ x4) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (hW : W.card = k * 4) (hb : ∀ v ∈ W, deg F W v ≤ bd6 u x2 x3 x4 v) : ∃ c, Equit F W 4 k c := by
  induction h : ∑ v ∈ W, deg F W v using Nat.strong_induction_on generalizing F u x2 x3 x4 with
  | _ e ih =>
    by_contra hno
    have main : ∀ u x2 x3 x4 : α, u ≠ x2 → u ≠ x3 → u ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
        (∀ v ∈ W, deg F W v ≤ bd6 u x2 x3 x4 v) → u ∈ W → 0 < deg F W u → False := by
      intro u x2 x3 x4 hu2 hu3 hu4 h23 h24 h34 hb huW hpos
      obtain ⟨x, hx⟩ := card_pos.1 hpos
      obtain ⟨hxW, hux⟩ := mem_filter.1 hx
      obtain ⟨F', g1, _, g3, g4, g5⟩ := del_edge huW hxW hux
      have hc := ih _ (h ▸ g3) F' u x2 x3 x4 hu2 hu3 hu4 h23 h24 h34
        (fun v hv => (g1 v).trans (hb v hv)) rfl
      obtain ⟨S, hSW, huS, hxS, hSk, hSi, hQ⟩ := start0 huW hxW hux g5 hc hno
      exact no_root hR hu2 hu3 hu4 h23 h24 h34 hW hb hno _ S hSW huS hSk hSi
        (insertion h23 h24 h34 hb hSW huS hSk hSi hno hxW hxS hQ) rfl
    have low : ∀ v, ¬ (v ∈ W ∧ 0 < deg F W v) → v ∈ W → deg F W v = 0 := fun v h h' => by
      by_contra h0; exact h ⟨h', Nat.pos_of_ne_zero h0⟩
    by_cases c1 : u ∈ W ∧ 0 < deg F W u
    · exact main u x2 x3 x4 hu2 hu3 hu4 h23 h24 h34 hb c1.1 c1.2
    by_cases c2 : x2 ∈ W ∧ 0 < deg F W x2
    · refine main x2 x3 x4 u h23 h24 hu2.symm h34 hu3.symm hu4.symm (fun v hv => ?_) c2.1 c2.2
      have a := hb v hv
      by_cases e : v = u
      · rw [e, low u c1 (e ▸ hv)]; omega
      · unfold bd6 bd4 at a ⊢
        rw [if_neg e] at a
        split_ifs at a ⊢ <;> first | omega | tauto
    by_cases c3 : x3 ∈ W ∧ 0 < deg F W x3
    · refine main x3 x4 u x2 h34 hu3.symm h23.symm hu4.symm h24.symm hu2 (fun v hv => ?_) c3.1 c3.2
      have a := hb v hv
      by_cases e : v = u
      · rw [e, low u c1 (e ▸ hv)]; omega
      by_cases e' : v = x2
      · rw [e', low x2 c2 (e' ▸ hv)]; omega
      · unfold bd6 bd4 at a ⊢
        rw [if_neg e, if_neg e'] at a
        split_ifs at a ⊢ <;> first | omega | tauto
    by_cases c4 : x4 ∈ W ∧ 0 < deg F W x4
    · refine main x4 u x2 x3 hu4.symm h24.symm h34.symm hu2 hu3 h23 (fun v hv => ?_) c4.1 c4.2
      have a := hb v hv
      by_cases e : v = u
      · rw [e, low u c1 (e ▸ hv)]; omega
      by_cases e' : v = x2
      · rw [e', low x2 c2 (e' ▸ hv)]; omega
      · unfold bd6 bd4 at a ⊢
        rw [if_neg e, if_neg e'] at a
        split_ifs at a ⊢ <;> first | omega | tauto
    refine hno (hs_all α 4 F W k hW fun v hv => ?_)
    have a := hb v hv
    by_cases e1 : v = u
    · rw [e1, low u c1 (e1 ▸ hv)]; omega
    by_cases e2 : v = x2
    · rw [e2, low x2 c2 (e2 ▸ hv)]; omega
    by_cases e3 : v = x3
    · rw [e3, low x3 c3 (e3 ▸ hv)]; omega
    by_cases e4 : v = x4
    · rw [e4, low x4 c4 (e4 ▸ hv)]; omega
    rw [bd6, if_neg e1, bd4, if_neg e2, if_neg (by tauto)] at a
    omega

/-- **`BKT(r, 4)` from the rooted statement**, for each `r` -/
theorem bkt_four_of_rooted {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hr : 2 ≤ r) (hR : RootedFour V r) (e : Fin (r * 4) ≃ V)
    (hmono : Monotone fun i => G.degree (e i)) (hbkt : BKT G r 4 e) : HasCliqueFactor G r := by
  have hn : Fintype.card V = r * 4 := by rw [← Fintype.card_congr e, Fintype.card_fin]
  obtain ⟨hb1, hb2⟩ := hbkt
  have i0 : 0 < r * 4 := by omega
  have i1 : 1 < r * 4 := by omega
  have i2 : 2 < r * 4 := by omega
  have i3 : 3 < r * 4 := by omega
  have i4 : 4 < r * 4 := by omega
  have ne : ∀ i j (hi : i < r * 4) (hj : j < r * 4), i ≠ j → e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ :=
    fun i j hi hj hij h => hij (Fin.mk.inj (e.injective h))
  have d0 := fun v => compl_bound G e hmono i0 (hb1 ⟨0, i0⟩ (by simp only; omega)) v (Nat.zero_le _)
  have d1 := fun v => compl_bound G e hmono i1 (hb1 ⟨1, i1⟩ (by simp only; omega)) v
  have d2 := fun v => compl_bound G e hmono i2 (hb1 ⟨2, i2⟩ (by simp only; omega)) v
  have d4 := fun v => compl_bound G e hmono i4 (hb2 ⟨4, i4⟩ rfl) v
  simp only at d0 d1 d2 d4
  refine factor_of_compl (fourHigh hR Gᶜ univ (e ⟨0, i0⟩) (e ⟨1, i1⟩) (e ⟨2, i2⟩) (e ⟨3, i3⟩)
    (ne _ _ _ _ (by omega)) (ne _ _ _ _ (by omega)) (ne _ _ _ _ (by omega)) (ne _ _ _ _ (by omega))
    (ne _ _ _ _ (by omega)) (ne _ _ _ _ (by omega)) (by rw [card_univ, hn]) fun v _ => ?_)
  unfold bd6 bd4
  have a0 := d0 v
  by_cases e0 : v = e ⟨0, i0⟩
  · rw [if_pos e0]; omega
  rw [if_neg e0]
  have n0 := index_ne e i0 e0
  have a1 := d1 v (by omega)
  by_cases e1 : v = e ⟨1, i1⟩
  · rw [if_pos e1]; omega
  rw [if_neg e1]
  have n1 := index_ne e i1 e1
  have a2 := d2 v (by omega)
  by_cases e2 : v = e ⟨2, i2⟩ ∨ v = e ⟨3, i3⟩
  · rw [if_pos e2]; omega
  rw [if_neg e2]
  push Not at e2
  have n2 := index_ne e i2 e2.1
  have n3 := index_ne e i3 e2.2
  have a4 := d4 v (by omega)
  omega

end CliqueFactors

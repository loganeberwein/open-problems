import SquareCover.Sound.Slices

/-! The part common to both leaf checkers: a passing packed comparison bounds the mass of every set
whose slices lie in the listed chords. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

variable {T : Lines.Tab} {V : ℕ → ℕ → ℕ} {n β N lim W e : ℕ}

theorem below_le {C D : ℕ} (hC : ∀ i, dig C i ≤ 2 ^ 40) (hD : ∀ i, dig D i < 2 ^ 15) (mi mj i z m : ℕ) :
    dig (Lines.below C D mi mj i z) m ≤ 2 ^ 41 := by
  have hz : z % 4194304 < 4194304 := Nat.mod_lt _ (by norm_num)
  have b : ∀ j, dig C j + (z % 4194304) * dig D j ≤ 2 ^ 41 := by
    intro j
    have h1 := hC j
    have h2 := Nat.mul_le_mul hz.le (hD j).le
    norm_num at h1 h2 ⊢; omega
  rw [lemma5 _ _ _ _ _ _ _ fun j => (b j).trans_lt (by norm_num)]
  exact b _

theorem below_zero {C D : ℕ} (hC : ∀ i, dig C i ≤ 2 ^ 40) (hD : ∀ i, dig D i < 2 ^ 15)
    (h0 : ∀ i, N ≤ i → dig C i = 0 ∧ dig D i = 0) (mi mj i z m : ℕ) (hm : N ≤ m) :
    dig (Lines.below C D mi mj i z) m = 0 := by
  have hz : z % 4194304 < 4194304 := Nat.mod_lt _ (by norm_num)
  rw [lemma5 _ _ _ _ _ _ _ fun j => ?_]
  · obtain ⟨a, b⟩ := h0 (m + (i * mi + (z / 4194304 - 12) * mj)) (by omega)
    rw [a, b]; simp
  · have h1 := hC j
    have h2 := Nat.mul_le_mul hz.le (hD j).le
    norm_num at h1 h2 ⊢; omega

/-- The value read at `(line a, position b)` with fractional part `ρ` is the mass below. -/
theorem table_value (hV : TableOK V n) (l b ρ : ℕ) (hρ : ρ < 4194304) :
    (((4194304 * ∑ j ∈ Finset.range (b - 8), V l j) + ρ * (if 8 ≤ b then V l (b - 8) else 0) : ℕ) : ℝ) =
      cumR (V l) n (((b : ℝ) - 8) * 4194304 + ρ) := by
  by_cases h : 8 ≤ b
  · rw [ite_eq_left h, ← cumR_eq (V l) n (b - 8) ρ hρ fun j hj => hV.zero l j (.inr hj)]
    congr 1; push_cast [Nat.cast_sub h]; ring
  · have hb : (b : ℝ) + 1 ≤ 8 := by exact_mod_cast not_le.1 h
    have hr : (ρ : ℝ) < 4194304 := by exact_mod_cast hρ
    rw [cumR_neg _ _ (by nlinarith), ite_eq_right h, Nat.sub_eq_zero_of_le (by omega)]; simp

theorem dig_below_v (hV : TableOK V n) (hT : PackOK T V n β N lim) {g h i z : ℕ} (hg : g ≤ n + 7) (hh : h ≤ n + 7) (hi : i ≤ 8)
    (hz : 12 * 4194304 ≤ z) (hz' : z < 21 * 4194304) :
    (dig (Lines.below T.CV T.WV 56 1 i z) ((β + g) * 56 + h) : ℝ) =
      if 8 ≤ g + i then cumR (V (g + i - 8)) n (((h : ℝ) - 20) * 4194304 + z) else 0 := by
  have hr := Nat.mod_lt z (show 0 < 4194304 by norm_num)
  have hn := hT.room.2
  have q1 : 12 ≤ z / 4194304 := by omega
  have q2 : z / 4194304 ≤ 20 := by omega
  rw [lemma5 _ _ _ _ _ _ _ fun j => ?_]
  · rw [show (β + g) * 56 + h + (i * 56 + (z / 4194304 - 12) * 1) = (β + (g + i)) * 56 + (h + (z / 4194304 - 12)) by ring,
      hT.cv _ (by omega) _ (by omega), hT.wv _ (by omega) _ (by omega)]
    by_cases c : 8 ≤ g + i
    · simp only [c, true_and, ite_true]
      rw [table_value hV _ _ _ hr]
      congr 1
      have e := Nat.div_add_mod z 4194304
      have e' : (4194304 : ℝ) * (z / 4194304 : ℕ) + (z % 4194304 : ℕ) = z := by exact_mod_cast e
      push_cast [Nat.cast_sub q1]
      linarith
    · simp [c]
  · obtain ⟨a, _, b, _⟩ := hT.bound j
    have h2 := Nat.mul_le_mul hr.le b.le
    norm_num at a h2 ⊢; omega

theorem dig_below_h (hV : TableOK V n) (hT : PackOK T V n β N lim) {g h i z : ℕ} (hg : g ≤ n + 7) (hh : h ≤ n + 7) (hi : i ≤ 8)
    (hz : 12 * 4194304 ≤ z) (hz' : z < 21 * 4194304) :
    (dig (Lines.below T.CH T.WH 1 56 i z) ((β + g) * 56 + h) : ℝ) =
      if 8 ≤ h + i then cumR (V (h + i - 8)) n (((g : ℝ) - 20) * 4194304 + z) else 0 := by
  have hr := Nat.mod_lt z (show 0 < 4194304 by norm_num)
  have hn := hT.room.2
  have q1 : 12 ≤ z / 4194304 := by omega
  have q2 : z / 4194304 ≤ 20 := by omega
  rw [lemma5 _ _ _ _ _ _ _ fun j => ?_]
  · rw [show (β + g) * 56 + h + (i * 1 + (z / 4194304 - 12) * 56) = (β + (g + (z / 4194304 - 12))) * 56 + (h + i) by ring,
      hT.ch _ (by omega) _ (by omega), hT.wh _ (by omega) _ (by omega)]
    by_cases c : 8 ≤ h + i
    · simp only [c, and_true, ite_true]
      rw [table_value hV _ _ _ hr]
      congr 1
      have e := Nat.div_add_mod z 4194304
      have e' : (4194304 : ℝ) * (z / 4194304 : ℕ) + (z % 4194304 : ℕ) = z := by exact_mod_cast e
      push_cast [Nat.cast_sub q1]
      linarith
    · simp [c]
  · obtain ⟨_, a, _, b⟩ := hT.bound j
    have h2 := Nat.mul_le_mul hr.le b.le
    norm_num at a h2 ⊢; omega

/-- Packed sum of the chords that are not skipped. -/
def acc (C W mi mj : ℕ) (sk : ℕ → Bool) (z : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range 8, if sk j then 0 else Lines.below C W mi mj (j + 1) (z j)

theorem dig_acc {C D : ℕ} (hC : ∀ i, dig C i ≤ 2 ^ 40) (hD : ∀ i, dig D i < 2 ^ 15) (mi mj : ℕ) (sk : ℕ → Bool) (z : ℕ → ℕ) (m : ℕ) :
    dig (acc C D mi mj sk z) m = ∑ j ∈ Finset.range 8, if sk j then 0 else dig (Lines.below C D mi mj (j + 1) (z j)) m := by
  rw [acc, dig_sum _ (2 ^ 41) _ 8 (by norm_num)]
  · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [dig_zero]
  · intro j i; split_ifs
    · simp [dig_zero]
    · exact below_le hC hD _ _ _ _ _

theorem dig_acc_le {C D : ℕ} (hC : ∀ i, dig C i ≤ 2 ^ 40) (hD : ∀ i, dig D i < 2 ^ 15) (mi mj : ℕ) (sk : ℕ → Bool) (z : ℕ → ℕ) (m : ℕ) :
    dig (acc C D mi mj sk z) m ≤ 2 ^ 44 := by
  rw [dig_acc hC hD]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ 41) fun j _ => ?_).trans (by simp)
  split_ifs
  · exact Nat.zero_le _
  · exact below_le hC hD _ _ _ _ _

/-- Contribution of chord `j` to line `a`, for lines `g + j - 3`. -/
noncomputable def lineTerm (V : ℕ → ℕ → ℕ) (n g h : ℕ) (sk : ℕ → Bool) (p q : ℕ → ℕ) (j : ℕ) : ℝ :=
  if sk j then 0 else if 8 ≤ g + (j + 1) then
    cumR (V (g + (j + 1) - 8)) n (((h : ℝ) - 20) * 4194304 + p j) - cumR (V (g + (j + 1) - 8)) n (((h : ℝ) - 20) * 4194304 + q j) else 0

theorem lineTerm_nonneg {g h : ℕ} {sk : ℕ → Bool} {p q : ℕ → ℕ} {j : ℕ} (H : sk j = false → q j ≤ p j) : 0 ≤ lineTerm V n g h sk p q j := by
  unfold lineTerm
  split_ifs with a b
  · exact le_rfl
  · have : (q j : ℝ) ≤ p j := by exact_mod_cast H (by simpa using a)
    exact sub_nonneg.2 (cumR_mono _ _ (by linarith))
  · exact le_rfl

/-- The lines' bounds sum up to the chords' terms. -/
theorem sum_lines (g h : ℕ) (sk : ℕ → Bool) (p q : ℕ → ℕ) (H : ∀ j < 8, sk j = false → q j ≤ p j) :
    ∑ a ∈ Finset.range (n + 1), (∑ j ∈ Finset.range 8, if g + (j + 1) = a + 8 then lineTerm V n g h sk p q j else 0)
      ≤ ∑ j ∈ Finset.range 8, lineTerm V n g h sk p q j := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  have h0 := lineTerm_nonneg (V := V) (n := n) (g := g) (h := h) (H j (Finset.mem_range.1 hj))
  by_cases c : ∃ a ∈ Finset.range (n + 1), g + (j + 1) = a + 8
  · obtain ⟨a, ha, hc⟩ := c
    rw [Finset.sum_eq_single_of_mem a ha fun b _ hb => ite_eq_right (by omega), ite_eq_left hc]
  · rw [Finset.sum_eq_zero fun a ha => ite_eq_right fun hc => c ⟨a, ha, hc⟩]; exact h0

/-- **Core of the leaf theorems.** -/
theorem leaf_core (hV : TableOK V n) (hT : PackOK T V n β N lim) (hW : 0 < W) (hlim : lim * 1000000 ≤ W * (1000000 + e) * 16777216)
    {kV kH : ℕ → Bool} {pV qV pH qH : ℕ → ℕ}
    (rV : ∀ j < 8, kV j = false → 12 * 4194304 ≤ qV j ∧ qV j ≤ pV j ∧ pV j < 21 * 4194304)
    (rH : ∀ j < 8, kH j = false → 12 * 4194304 ≤ qH j ∧ qH j ≤ pH j ∧ pH j < 21 * 4194304)
    (ht : Nat.beq (Nat.land (T.L + (acc T.CV T.WV 56 1 kV qV + acc T.CH T.WH 1 56 kH qH) -
      (acc T.CV T.WV 56 1 kV pV + acc T.CH T.WH 1 56 kH pH)) T.G) T.G = true)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {g h : ℤ} (g1 : -4 ≤ g) (g2 : g ≤ n + 3) (h1 : -4 ≤ h) (h2 : h ≤ n + 3)
    (sV : ∀ (a : ℕ) (y : ℝ), ((a : ℝ) / 4, y) ∈ S → ∃ j : ℕ, j < 8 ∧ (a : ℤ) = g + j - 3 ∧ kV j = false ∧
      (qV j : ℝ) + (h - 16) * 4194304 ≤ y * 16777216 ∧ y * 16777216 ≤ pV j + (h - 16) * 4194304)
    (sH : ∀ (a : ℕ) (x : ℝ), (x, (a : ℝ) / 4) ∈ S → ∃ j : ℕ, j < 8 ∧ (a : ℤ) = h + j - 3 ∧ kH j = false ∧
      (qH j : ℝ) + (g - 16) * 4194304 ≤ x * 16777216 ∧ x * 16777216 ≤ pH j + (g - 16) * 4194304) :
    lineMeasure V n W S ≤ 1 + e / 1000000 := by
  obtain ⟨g', hg⟩ : ∃ g' : ℕ, g = g' - 4 := ⟨(g + 4).toNat, by omega⟩
  obtain ⟨h', hh⟩ : ∃ h' : ℕ, h = h' - 4 := ⟨(h + 4).toNat, by omega⟩
  have hg' : g' ≤ n + 7 := by omega
  have hh' : h' ≤ n + 7 := by omega
  have hn := hT.room
  have bV : ∀ i, dig T.CV i ≤ 2 ^ 40 := fun i => (hT.bound i).1
  have bH : ∀ i, dig T.CH i ≤ 2 ^ 40 := fun i => (hT.bound i).2.1
  have wV : ∀ i, dig T.WV i < 2 ^ 15 := fun i => (hT.bound i).2.2.1
  have wH : ∀ i, dig T.WH i < 2 ^ 15 := fun i => (hT.bound i).2.2.2
  have da : ∀ z z' i, dig (acc T.CV T.WV 56 1 kV z + acc T.CH T.WH 1 56 kH z') i
      = dig (acc T.CV T.WV 56 1 kV z) i + dig (acc T.CH T.WH 1 56 kH z') i := fun z z' i =>
    dig_add (fun i => by
      have a := dig_acc_le bV wV 56 1 kV z i
      have b := dig_acc_le bH wH 1 56 kH z' i
      norm_num at a b ⊢; omega) i
  have dl : ∀ z z' i, dig (acc T.CV T.WV 56 1 kV z + acc T.CH T.WH 1 56 kH z') i ≤ 2 ^ 45 := fun z z' i => by
    rw [da]
    have a := dig_acc_le bV wV 56 1 kV z i
    have b := dig_acc_le bH wH 1 56 kH z' i
    norm_num at a b ⊢; omega
  choose l hl hl' using hT.limit'
  have z1 : ∀ z i, N ≤ i → dig (acc T.CV T.WV 56 1 kV z) i = 0 := fun z i hi => by
    rw [dig_acc bV wV]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · rfl
    · exact below_zero bV wV (fun i hi => ⟨(hT.empty i hi).1, (hT.empty i hi).2.2.1⟩) _ _ _ _ _ hi
  have z2 : ∀ z i, N ≤ i → dig (acc T.CH T.WH 1 56 kH z) i = 0 := fun z i hi => by
    rw [dig_acc bH wH]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · rfl
    · exact below_zero bH wH (fun i hi => ⟨(hT.empty i hi).2.1, (hT.empty i hi).2.2.2⟩) _ _ _ _ _ hi
  have key := (lemma4c hT.guard hl' hl (dl pV pH) (dl qV qH) (fun i hi => by rw [da, z1 _ _ hi, z2 _ _ hi])).1 ht
    ((β + g') * 56 + h') (by have := hn.1; have := hn.2; nlinarith)
  have hlm : l ((β + g') * 56 + h') = lim := by
    have a := hl' ((β + g') * 56 + h')
    rw [ite_eq_left (by have := hn.1; have := hn.2; nlinarith), hT.limit _ (by omega) _ (by omega)] at a
    omega
  rw [hlm, da, da, dig_acc bV wV, dig_acc bV wV, dig_acc bH wH, dig_acc bH wH] at key
  have key' : ∑ j ∈ Finset.range 8, lineTerm V n g' h' kV pV qV j + ∑ j ∈ Finset.range 8, lineTerm V n h' g' kH pH qH j ≤ lim := by
    have k : (((∑ j ∈ Finset.range 8, if kV j then 0 else dig (Lines.below T.CV T.WV 56 1 (j + 1) (pV j)) ((β + g') * 56 + h')) +
        (∑ j ∈ Finset.range 8, if kH j then 0 else dig (Lines.below T.CH T.WH 1 56 (j + 1) (pH j)) ((β + g') * 56 + h')) : ℕ) : ℝ) ≤
        ((lim + ((∑ j ∈ Finset.range 8, if kV j then 0 else dig (Lines.below T.CV T.WV 56 1 (j + 1) (qV j)) ((β + g') * 56 + h')) +
        (∑ j ∈ Finset.range 8, if kH j then 0 else dig (Lines.below T.CH T.WH 1 56 (j + 1) (qH j)) ((β + g') * 56 + h'))) : ℕ) : ℝ) := by
      exact_mod_cast key
    push_cast at k
    have eV : ∑ j ∈ Finset.range 8, lineTerm V n g' h' kV pV qV j =
        (∑ j ∈ Finset.range 8, if kV j then (0 : ℝ) else (dig (Lines.below T.CV T.WV 56 1 (j + 1) (pV j)) ((β + g') * 56 + h') : ℝ)) -
        (∑ j ∈ Finset.range 8, if kV j then (0 : ℝ) else (dig (Lines.below T.CV T.WV 56 1 (j + 1) (qV j)) ((β + g') * 56 + h') : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      unfold lineTerm
      by_cases c : kV j = true
      · simp [c]
      · obtain ⟨r1, r2, r3⟩ := rV j hj (by simpa using c)
        rw [ite_eq_right c, ite_eq_right c, ite_eq_right c, dig_below_v hV hT hg' hh' (Nat.succ_le_of_lt hj) (r1.trans r2) r3, dig_below_v hV hT hg' hh' (Nat.succ_le_of_lt hj) r1 (r2.trans_lt r3)]
        split_ifs <;> first | rfl | exact (sub_self _).symm
    have eH : ∑ j ∈ Finset.range 8, lineTerm V n h' g' kH pH qH j =
        (∑ j ∈ Finset.range 8, if kH j then (0 : ℝ) else (dig (Lines.below T.CH T.WH 1 56 (j + 1) (pH j)) ((β + g') * 56 + h') : ℝ)) -
        (∑ j ∈ Finset.range 8, if kH j then (0 : ℝ) else (dig (Lines.below T.CH T.WH 1 56 (j + 1) (qH j)) ((β + g') * 56 + h') : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      unfold lineTerm
      by_cases c : kH j = true
      · simp [c]
      · obtain ⟨r1, r2, r3⟩ := rH j hj (by simpa using c)
        rw [ite_eq_right c, ite_eq_right c, ite_eq_right c, dig_below_h hV hT hg' hh' (Nat.succ_le_of_lt hj) (r1.trans r2) r3, dig_below_h hV hT hg' hh' (Nat.succ_le_of_lt hj) r1 (r2.trans_lt r3)]
        split_ifs <;> first | rfl | exact (sub_self _).symm
    rw [eV, eH]; linarith
  -- one slice
  have slice : ∀ (g₁ h₁ : ℕ) (sk : ℕ → Bool) (p q : ℕ → ℕ), (∀ j < 8, sk j = false → 12 * 4194304 ≤ q j ∧ q j ≤ p j ∧ p j < 21 * 4194304) →
      ∀ (a : ℕ) (f : ℝ → ℝ × ℝ), (∀ y : ℝ, f y ∈ S → ∃ j : ℕ, j < 8 ∧ (a : ℤ) = ((g₁ : ℤ) - 4) + j - 3 ∧ sk j = false ∧
        (q j : ℝ) + (((h₁ : ℝ) - 4) - 16) * 4194304 ≤ y * 16777216 ∧ y * 16777216 ≤ p j + (((h₁ : ℝ) - 4) - 16) * 4194304) →
      ∃ l h : ℝ, l ≤ h ∧ (∀ y, f y ∈ S → l ≤ y * 16777216 ∧ y * 16777216 ≤ h) ∧
        cumR (V a) n h - cumR (V a) n l ≤ ∑ j ∈ Finset.range 8, if g₁ + (j + 1) = a + 8 then lineTerm V n g₁ h₁ sk p q j else 0 := by
    intro g₁ h₁ sk p q hr a f hf
    have nn : ∀ j ∈ Finset.range 8, 0 ≤ if g₁ + (j + 1) = a + 8 then lineTerm V n g₁ h₁ sk p q j else 0 := by
      intro j hj
      split_ifs
      · exact lineTerm_nonneg fun hs => (hr j (Finset.mem_range.1 hj) hs).2.1
      · exact le_rfl
    by_cases c : ∃ j : ℕ, j < 8 ∧ (a : ℤ) = ((g₁ : ℤ) - 4) + j - 3 ∧ sk j = false
    · obtain ⟨j, hj, ha, hs⟩ := c
      obtain ⟨r1, r2, r3⟩ := hr j hj hs
      refine ⟨(q j : ℝ) + (((h₁ : ℝ) - 4) - 16) * 4194304, p j + (((h₁ : ℝ) - 4) - 16) * 4194304, ?_, ?_, ?_⟩
      · have : (q j : ℝ) ≤ p j := by exact_mod_cast r2
        linarith
      · intro y hy
        obtain ⟨i, _, hi, _, b⟩ := hf y hy
        obtain rfl : i = j := by omega
        exact b
      · refine le_trans (le_of_eq ?_) (Finset.single_le_sum nn (Finset.mem_range.2 hj))
        rw [ite_eq_left (by omega), lineTerm, ite_eq_right (by simp [hs]), ite_eq_left (by omega), show g₁ + (j + 1) - 8 = a by omega]
        congr 2 <;> ring
    · refine ⟨0, 0, le_rfl, ?_, ?_⟩
      · intro y hy
        obtain ⟨i, a1, a2, a3, _⟩ := hf y hy
        exact absurd ⟨i, a1, a2, a3⟩ c
      · rw [sub_self]; exact Finset.sum_nonneg nn
  have m := lineMeasure_le (V := V) (n := n) hW hS _ _
    (fun a _ => slice g' h' kV pV qV rV a (fun y => ((a : ℝ) / 4, y)) (by
      intro y hy; have := sV a y hy; rw [hg, hh] at this; push_cast at this; exact this))
    (fun a _ => slice h' g' kH pH qH rH a (fun x => (x, (a : ℝ) / 4)) (by
      intro y hy; have := sH a y hy; rw [hg, hh] at this; push_cast at this; exact this))
  refine m.trans ?_
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hl2 : (lim : ℝ) * 1000000 ≤ W * (1000000 + e) * 16777216 := by exact_mod_cast hlim
  calc _ ≤ ENNReal.ofReal (1 + e / 1000000) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity), Finset.sum_add_distrib]
        have s1 := sum_lines (V := V) (n := n) g' h' kV pV qV fun j hj hs => (rV j hj hs).2.1
        have s2 := sum_lines (V := V) (n := n) h' g' kH pH qH fun j hj hs => (rH j hj hs).2.1
        have : (1 + (e : ℝ) / 1000000) * (W * 16777216) = W * (1000000 + e) * 16777216 / 1000000 := by ring
        rw [this, le_div_iff₀ (by norm_num)]
        linarith
    _ = _ := by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
        norm_num

end SquareCover.Sound

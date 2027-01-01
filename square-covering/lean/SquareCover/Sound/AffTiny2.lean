import SquareCover.Sound.AffTiny1

/-! Tiny tilts on a side, part 2: masses of chords on rows and on the integer lines. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

theorem clamp_unit (r : ℝ) (b : ℕ) : clamp (r * 16777216) b = 16777216 * min (1 / 4) (max 0 (r - b / 4)) := by
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_max_of_nonneg _ _ (by norm_num), clamp]
  congr 1
  · norm_num
  · congr 1
    · norm_num
    · ring

theorem cu_eq (v : ℕ → ℕ) (r : ℝ) : cu v r = ∑ b ∈ Finset.range 40, (v b : ℝ) * min (1 / 4) (max 0 (r - b / 4)) := by
  unfold cu cumR
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [clamp_unit]; ring

/-- Values at and near a grid point. -/
theorem cu_at (v : ℕ → ℕ) {j : ℕ} (hj : j < 40) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 4) :
    cu v (j / 4 + r) = (∑ b ∈ Finset.range j, (v b : ℝ)) / 4 + v j * r := by
  unfold cu
  rw [show ((j : ℝ) / 4 + r) * 16777216 = j * 4194304 + r * 16777216 by ring, cumR_at v hj (by linarith) (by linarith)]
  ring

theorem cu_at' (v : ℕ → ℕ) {j : ℕ} (hj : j < 40) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 4) :
    cu v (((j + 1 : ℕ) : ℝ) / 4 - r) = (∑ b ∈ Finset.range (j + 1), (v b : ℝ)) / 4 - v j * r := by
  have := cu_at v hj (r := 1 / 4 - r) (by linarith) (by linarith)
  rw [show ((j + 1 : ℕ) : ℝ) / 4 - r = j / 4 + (1 / 4 - r) by push_cast; ring, this, Finset.sum_range_succ]; ring

/-! ### Rows -/

/-- Length of `[0, r]` that is farther than `1/4` from the integer lines. -/
noncomputable def Fi (r : ℝ) : ℝ := ∑ m ∈ Finset.range 10, min (1 / 2) (max 0 (r - m))

theorem two_min (x : ℝ) : min (1 / 4) (max 0 x) + min (1 / 4) (max 0 (x - 1 / 4)) = min (1 / 2) (max 0 x) := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith)]; norm_num
  rcases le_total x (1 / 4) with h' | h'
  · rw [max_eq_right h, max_eq_left (by linarith), min_eq_right h', min_eq_right (by norm_num), min_eq_right (by linarith)]; ring
  rcases le_total x (1 / 2) with h2 | h2
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left h', min_eq_right (by linarith), min_eq_right h2]; ring
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left h', min_eq_left (by linarith), min_eq_left h2]; norm_num
theorem four_min (x : ℝ) : min (1 / 4) (max 0 x) + min (1 / 4) (max 0 (x - 1 / 4)) + min (1 / 4) (max 0 (x - 1 / 2)) + min (1 / 4) (max 0 (x - 3 / 4)) = min 1 (max 0 x) := by
  have a := two_min x
  have b := two_min (x - 1 / 2)
  rw [show x - 1 / 2 - 1 / 4 = x - 3 / 4 by ring] at b
  rw [a, add_assoc, b]
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith)]; norm_num
  rcases le_total x (1 / 2) with h2 | h2
  · rw [max_eq_right h, max_eq_left (by linarith), min_eq_right h2, min_eq_right (by norm_num), min_eq_right (by linarith)]; ring
  rcases le_total x 1 with h3 | h3
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left h2, min_eq_right (by linarith), min_eq_right h3]; ring
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left h2, min_eq_left (by linarith), min_eq_left h3]; norm_num

/-- The two densities on a row. -/
def nr (j : ℕ) : ℕ := tb bnT j
def fr (j : ℕ) : ℕ := tb bfT j

theorem rowv_eq {j : ℕ} (hj : j < 12) (b : ℕ) : rowv j b = if b % 4 = 0 ∨ b % 4 = 1 then fr j else nr j := by
  unfold rowv sh
  rw [cond_ble_neg (by omega)]
  have : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h : (b + 1) % 4 = (b % 4 + 1) % 4 := by omega
  rw [h]
  generalize b % 4 = m at this
  interval_cases m <;> rfl

theorem one_sum {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 10) : ∑ m ∈ Finset.range 10, min 1 (max 0 (r - m)) = r := by
  have : ∀ N : ℕ, ∑ m ∈ Finset.range N, min 1 (max 0 (r - m)) = min (N : ℝ) r := fun N => by
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      rcases le_total r N with h | h
      · rw [min_eq_right h, max_eq_left (by linarith), min_eq_right (by norm_num), min_eq_right (by linarith)]; ring
      rcases le_total r (N + 1) with h' | h'
      · rw [min_eq_left h, max_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h']; ring
      · rw [min_eq_left h, max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left h']
  rw [this]; push_cast; exact min_eq_right h1

theorem cu_row {j : ℕ} (hj : j < 12) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 10) : cu (rowv j) r = nr j * r + (fr j - nr j) * Fi r := by
  rw [cu_eq]
  have block : ∀ g : ℕ → ℝ, ∑ b ∈ Finset.range 40, g b = ∑ m ∈ Finset.range 10, (g (4 * m) + g (4 * m + 1) + g (4 * m + 2) + g (4 * m + 3)) := fun g => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [block]
  have e1 : (nr j : ℝ) * r = nr j * ∑ m ∈ Finset.range 10, min 1 (max 0 (r - (m : ℕ))) := by rw [one_sum h0 h1]
  rw [e1]
  unfold Fi
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [rowv_eq hj, rowv_eq hj, rowv_eq hj, rowv_eq hj, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e0 : r - ((4 * m : ℕ) : ℝ) / 4 = r - m := by push_cast; ring
  have e1 : r - ((4 * m + 1 : ℕ) : ℝ) / 4 = r - m - 1 / 4 := by push_cast; ring
  have e2 : r - ((4 * m + 2 : ℕ) : ℝ) / 4 = r - m - 1 / 2 := by push_cast; ring
  have e3 : r - ((4 * m + 3 : ℕ) : ℝ) / 4 = r - m - 3 / 4 := by push_cast; ring
  rw [e0, e1, e2, e3, ← four_min, ← two_min]; ring

theorem Fi_mono : Monotone Fi := fun _ _ h => Finset.sum_le_sum fun m _ => min_le_min le_rfl (max_le_max le_rfl (by linarith))

theorem Fi_lip {l h : ℝ} (h0 : 0 ≤ l) (hh : l ≤ h) (h1 : h ≤ 10) : 0 ≤ Fi h - Fi l ∧ Fi h - Fi l ≤ h - l := by
  refine ⟨sub_nonneg.2 (Fi_mono hh), ?_⟩
  conv_rhs => rw [← one_sum (h0.trans hh) h1, ← one_sum h0 (hh.trans h1), ← Finset.sum_sub_distrib]
  unfold Fi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have a : ∀ x : ℝ, min 1 (max 0 x) - min (1 / 2) (max 0 x) = min (1 / 2) (max 0 (x - 1 / 2)) := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith)]; norm_num
    rcases le_total x (1 / 2) with h2 | h2
    · rw [max_eq_right h, max_eq_left (by linarith), min_eq_right (by linarith), min_eq_right h2]; norm_num
    rcases le_total x 1 with h3 | h3
    · rw [max_eq_right h, max_eq_right (by linarith), min_eq_right h3, min_eq_left h2, min_eq_right (by linarith)]
    · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left h3, min_eq_left h2, min_eq_left (by linarith)]; norm_num
  have m1 : min (1 / 2) (max 0 (l - m - 1 / 2)) ≤ min (1 / 2) (max 0 (h - m - 1 / 2)) := min_le_min le_rfl (max_le_max le_rfl (by linarith))
  rw [← a, ← a] at m1; linarith

theorem Fi_add {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 9) : Fi (r + 1) = Fi r + 1 / 2 := by
  unfold Fi
  rw [Finset.sum_range_succ' (n := 9), Finset.sum_range_succ (n := 9)]
  have e : ∀ m : ℕ, r + 1 - ((m + 1 : ℕ) : ℝ) = r - m := fun m => by push_cast; ring
  simp only [e]
  rw [Nat.cast_zero, max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (a := 0) (b := r - ((9 : ℕ) : ℝ)) (by push_cast; linarith), min_eq_right (by norm_num)]
  ring

theorem Fi_at {M : ℕ} (hM : M < 10) {r : ℝ} (h0 : (M : ℝ) - 1 / 2 ≤ r) (h1 : r ≤ M + 1 / 2) : Fi r = M / 2 + max 0 (r - M) := by
  have t : ∀ m ∈ Finset.range 10, min (1 / 2) (max 0 (r - (m : ℕ))) = if m < M then (1 / 2 : ℝ) else if m = M then max 0 (r - M) else 0 := fun m _ => by
    split_ifs with a b
    · have : (m : ℝ) + 1 ≤ M := by exact_mod_cast a
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    · subst b; exact min_eq_right (max_le (by norm_num) (by linarith))
    · have : (M : ℝ) + 1 ≤ m := by exact_mod_cast (show M + 1 ≤ m by omega)
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  unfold Fi
  rw [Finset.sum_congr rfl t]
  generalize max 0 (r - M) = u
  interval_cases M <;> simp [Finset.sum_range_succ] <;> ring

/-- Mass of a chord on row `j`. -/
noncomputable def rm (j : ℕ) (l h : ℝ) : ℝ := cu (rowv j) h - cu (rowv j) l

theorem rm_eq {j : ℕ} (hj : j < 12) {l h : ℝ} (h0 : 0 ≤ l) (hh : l ≤ h) (h1 : h ≤ 10) :
    rm j l h = nr j * ((h - l) - (Fi h - Fi l)) + fr j * (Fi h - Fi l) := by
  unfold rm; rw [cu_row hj (h0.trans hh) h1, cu_row hj h0 (hh.trans h1)]; ring

theorem rm_nil (j : ℕ) (l : ℝ) : rm j l l = 0 := sub_self _

section
variable {j : ℕ} (hj : j < 12) {l h : ℝ} (h0 : 0 ≤ l) (hh : l ≤ h) (h1 : h ≤ 10)
include hj h0 hh h1

/-- Density bound. -/
theorem rm_dens {b : ℝ} (hn : (nr j : ℝ) ≤ b) (hf : (fr j : ℝ) ≤ b) : rm j l h ≤ b * (h - l) := by
  obtain ⟨a1, a2⟩ := Fi_lip h0 hh h1
  rw [rm_eq hj h0 hh h1]; nlinarith

/-- A little more than one period. -/
theorem rm_full {b : ℝ} (hn : (nr j : ℝ) ≤ b) (hf : (fr j : ℝ) ≤ b) (hl : 1 ≤ h - l) : rm j l h ≤ (nr j + fr j) / 2 + b * (h - l - 1) := by
  have p := Fi_add h0 (by linarith)
  obtain ⟨a1, a2⟩ := Fi_lip (l := l + 1) (h := h) (by linarith) (by linarith) h1
  rw [rm_eq hj h0 hh h1]; nlinarith

/-- Less than one period. -/
theorem rm_part {b : ℝ} (hn : b ≤ (nr j : ℝ)) (hf : b ≤ (fr j : ℝ)) (hl : h - l ≤ 1) (h2 : l ≤ 9) : rm j l h ≤ (nr j + fr j) / 2 - b * (1 - (h - l)) := by
  have p := Fi_add h0 h2
  obtain ⟨a1, a2⟩ := Fi_lip (l := h) (h := l + 1) (by linarith) (by linarith) (by linarith)
  rw [rm_eq hj h0 hh h1]; nlinarith

/-- Rows without mass near the integer lines; `[2, 5/2]` and `[3, 7/2]` are the zones that matter. -/
theorem rm_zone (hn : nr j = 0) (hl : h - l ≤ 1) (h2 : 3 / 2 ≤ l) (h3 : l ≤ 3) {M : ℝ} (m0 : 0 ≤ M) (m1 : 5 / 2 - l ≤ M) (m2 : h - 3 ≤ M) (m3 : h - l - 1 / 2 ≤ M) :
    rm j l h ≤ fr j * M := by
  rw [rm_eq hj h0 hh h1, hn, Nat.cast_zero, zero_mul, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have F2 : ∀ r : ℝ, 3 / 2 ≤ r → r ≤ 5 / 2 → Fi r = 1 + max 0 (r - 2) := fun r a b => by
    have := Fi_at (M := 2) (by norm_num) (r := r) (by push_cast; linarith) (by push_cast; linarith); push_cast at this; linarith
  have F3 : ∀ r : ℝ, 5 / 2 ≤ r → r ≤ 7 / 2 → Fi r = 3 / 2 + max 0 (r - 3) := fun r a b => by
    have := Fi_at (M := 3) (by norm_num) (r := r) (by push_cast; linarith) (by push_cast; linarith); push_cast at this; linarith
  have F4 : ∀ r : ℝ, 7 / 2 ≤ r → r ≤ 4 → Fi r = 2 := fun r a b => by
    have := Fi_at (M := 4) (by norm_num) (r := r) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; rw [max_eq_left (by linarith)] at this; linarith
  rcases le_total l (5 / 2) with a | a
  · rw [F2 l h2 a]
    have k := le_max_right 0 (l - 2)
    have k0 := le_max_left 0 (l - 2)
    rcases le_total h (5 / 2) with b | b
    · rw [F2 h (by linarith) b]
      rcases le_total h 2 with d | d
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (a := 0) (b := h - 2) (by linarith)]; linarith
    rcases le_total h (7 / 2) with b' | b'
    · rw [F3 h b b']
      rcases le_total h 3 with d | d
      · rw [max_eq_left (a := 0) (b := h - 3) (by linarith)]; linarith
      · rw [max_eq_right (a := 0) (b := h - 3) (by linarith)]; linarith
    · rw [F4 h b' (by linarith)]; linarith
  · rw [F3 l a (by linarith), max_eq_left (by linarith)]
    rcases le_total h (7 / 2) with b' | b'
    · rw [F3 h (by linarith) b']
      rcases le_total h 3 with d | d
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
    · rw [F4 h b' (by linarith)]; linarith
end

/-- Two rows whose chords together cover at most one period and overlap a little. -/
theorem rm_union {i j : ℕ} (hi : i < 12) (hj : j < 12) {l h l' h' N F m : ℝ} (h0 : 0 ≤ l) (a1 : l ≤ l') (a2 : l' ≤ h) (a3 : h ≤ h') (hl : h' - l ≤ 1) (h1 : h' ≤ 10)
    (h9 : l ≤ 9) (n1 : (nr i : ℝ) ≤ N) (n2 : (nr j : ℝ) ≤ N) (f1 : (fr i : ℝ) ≤ F) (f2 : (fr j : ℝ) ≤ F) (mn : (nr i : ℝ) ≤ m ∨ (nr j : ℝ) ≤ m) (mf : (fr i : ℝ) ≤ m ∨ (fr j : ℝ) ≤ m) :
    rm i l h + rm j l' h' ≤ (N + F) / 2 + m * (h - l') := by
  rw [rm_eq hi h0 (a1.trans a2) (a3.trans h1), rm_eq hj (h0.trans a1) (a2.trans a3) h1]
  have p := Fi_add h0 h9
  obtain ⟨b1, b2⟩ := Fi_lip h0 a1 (by linarith)
  obtain ⟨c1, c2⟩ := Fi_lip (h0.trans a1) a2 (by linarith)
  obtain ⟨d1, d2⟩ := Fi_lip (l := h) (h := h') (by linarith) a3 h1
  obtain ⟨e1, e2⟩ := Fi_lip (l := h') (h := l + 1) (by linarith) (by linarith) (by linarith)
  have n0 : (0 : ℝ) ≤ nr i := Nat.cast_nonneg _
  have n0' : (0 : ℝ) ≤ nr j := Nat.cast_nonneg _
  have f0 : (0 : ℝ) ≤ fr i := Nat.cast_nonneg _
  have f0' : (0 : ℝ) ≤ fr j := Nat.cast_nonneg _
  -- lengths in the two zones: before the overlap, overlap, after it
  have gen : ∀ {a b c u v N m : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ u → 0 ≤ v → u ≤ N → v ≤ N → (u ≤ m ∨ v ≤ m) → a + b + c ≤ 1 / 2 → u * (a + b) + v * (b + c) ≤ N / 2 + m * b := by
    intro a b c u v N m ha hb hc hu hv g1 g2 g3 g
    have hN := hu.trans g1
    rcases g3 with g3 | g3
    · nlinarith [mul_le_mul_of_nonneg_right g1 ha, mul_le_mul_of_nonneg_right g2 hb, mul_le_mul_of_nonneg_right g2 hc, mul_le_mul_of_nonneg_right g3 hb, mul_le_mul_of_nonneg_left g hN]
    · nlinarith [mul_le_mul_of_nonneg_right g1 ha, mul_le_mul_of_nonneg_right g1 hb, mul_le_mul_of_nonneg_right g2 hc, mul_le_mul_of_nonneg_right g3 hb, mul_le_mul_of_nonneg_left g hN]
  have A := gen (a := l' - l - (Fi l' - Fi l)) (b := h - l' - (Fi h - Fi l')) (c := h' - h - (Fi h' - Fi h)) (by linarith) (by linarith) (by linarith) n0 n0' n1 n2 mn (by linarith)
  have B := gen (a := Fi l' - Fi l) (b := Fi h - Fi l') (c := Fi h' - Fi h) b1 c1 d1 f0 f0' f1 f2 mf (by linarith)
  linarith

/-! ### Integer lines -/

/-- Mass below height `j/4`. -/
noncomputable def La (j : ℕ) : ℝ := (∑ b ∈ Finset.range j, (linv b : ℝ)) / 4

theorem line_near {j : ℕ} (hj : j < 39) {r : ℝ} (h0 : -(1 / 4) ≤ r) (h1 : r ≤ 1 / 4) :
    (0 ≤ r ∧ cu linv (((j + 1 : ℕ) : ℝ) / 4 + r) = La (j + 1) + linv (j + 1) * r) ∨ (r ≤ 0 ∧ cu linv (((j + 1 : ℕ) : ℝ) / 4 + r) = La (j + 1) + linv j * r) := by
  rcases le_total 0 r with h | h
  · exact .inl ⟨h, by rw [cu_at linv (by omega) h h1]; rfl⟩
  · refine .inr ⟨h, ?_⟩
    have := cu_at' linv (j := j) (by omega) (r := -r) (by linarith) (by linarith)
    rw [sub_neg_eq_add] at this
    rw [this]; unfold La; ring

/-- A position inside a quarter, up to `ε`. -/
theorem line_mid {j : ℕ} (hj : j < 38) {r ε : ℝ} (ε0 : 0 ≤ ε) (e0 : ε ≤ 1 / 4) (h0 : -ε ≤ r) (h1 : r ≤ 1 / 4 + ε) {u u' w w' : ℝ}
    (hu : 0 ≤ u) (hu' : 0 ≤ u') (hw : 0 ≤ w) (hw' : 0 ≤ w') (k1 : (linv (j + 1) : ℝ) - linv j ≤ u) (k2 : (linv (j + 2) : ℝ) - linv (j + 1) ≤ u')
    (k3 : (linv j : ℝ) - linv (j + 1) ≤ w) (k4 : (linv (j + 1) : ℝ) - linv (j + 2) ≤ w') :
    cu linv (((j + 1 : ℕ) : ℝ) / 4 + r) ≤ La (j + 1) + linv (j + 1) * r + ε * (u + u') ∧
      La (j + 1) + linv (j + 1) * r - ε * (w + w') ≤ cu linv (((j + 1 : ℕ) : ℝ) / 4 + r) := by
  rcases le_total r 0 with h | h
  · have := cu_at' linv (j := j) (by omega) (r := -r) (by linarith) (by linarith)
    rw [sub_neg_eq_add] at this
    rw [this]
    have e : (∑ b ∈ Finset.range (j + 1), (linv b : ℝ)) / 4 = La (j + 1) := rfl
    rw [e]
    have q : 0 ≤ -r := by linarith
    have q' : -r ≤ ε := by linarith
    constructor <;> nlinarith [mul_nonneg ε0 hu, mul_nonneg ε0 hu', mul_nonneg ε0 hw, mul_nonneg ε0 hw', mul_le_mul_of_nonneg_right k1 q, mul_le_mul_of_nonneg_right k3 q, mul_le_mul_of_nonneg_left q' hu, mul_le_mul_of_nonneg_left q' hw]
  rcases le_total r (1 / 4) with h' | h'
  · rw [cu_at linv (by omega) h h']
    have e : (∑ b ∈ Finset.range (j + 1), (linv b : ℝ)) / 4 = La (j + 1) := rfl
    rw [e]
    constructor <;> nlinarith [mul_nonneg ε0 hu, mul_nonneg ε0 hu', mul_nonneg ε0 hw, mul_nonneg ε0 hw']
  · have := cu_at linv (j := j + 2) (by omega) (r := r - 1 / 4) (by linarith) (by linarith)
    rw [show ((j + 2 : ℕ) : ℝ) / 4 + (r - 1 / 4) = ((j + 1 : ℕ) : ℝ) / 4 + r by push_cast; ring] at this
    rw [this]
    have e : (∑ b ∈ Finset.range (j + 2), (linv b : ℝ)) / 4 = La (j + 1) + linv (j + 1) / 4 := by rw [Finset.sum_range_succ]; unfold La; ring
    rw [e]
    have q : 0 ≤ r - 1 / 4 := by linarith
    have q' : r - 1 / 4 ≤ ε := by linarith
    constructor <;> nlinarith [mul_nonneg ε0 hu, mul_nonneg ε0 hu', mul_nonneg ε0 hw, mul_nonneg ε0 hw', mul_le_mul_of_nonneg_right k2 q, mul_le_mul_of_nonneg_right k4 q, mul_le_mul_of_nonneg_left q' hu', mul_le_mul_of_nonneg_left q' hw']

/-- Slope bound over a range of heights. -/
theorem line_slope {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 40) {b : ℝ} (hb : ∀ m, i ≤ m → m < j → (linv m : ℝ) ≤ b) {l h : ℝ} (h0 : (i : ℝ) / 4 ≤ l) (hh : l ≤ h) (h1 : h ≤ (j : ℝ) / 4) :
    cu linv h - cu linv l ≤ b * (h - l) := by
  rw [cu_eq, cu_eq, ← Finset.sum_sub_distrib]
  rcases hij.eq_or_lt with rfl | hij
  · have : h = l := by linarith
    subst this; simp
  have b0 : 0 ≤ b := (Nat.cast_nonneg _).trans (hb i le_rfl hij)
  have t : ∀ r : ℝ, 0 ≤ r → r ≤ 10 → ∑ m ∈ Finset.range 40, min (1 / 4) (max 0 (r - (m : ℕ) / 4)) = r := fun r r0 r1 => by
    have := cu_row (j := 0) (by norm_num) r0 r1
    have e : ∀ N : ℕ, ∑ m ∈ Finset.range N, min (1 / 4) (max 0 (r - (m : ℕ) / 4)) = min ((N : ℝ) / 4) r := fun N => by
      induction N with
      | zero => simp [r0]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; push_cast
        rcases le_total r (N / 4) with h | h
        · rw [min_eq_right h, max_eq_left (by linarith), min_eq_right (by norm_num), min_eq_right (by linarith)]; ring
        rcases le_total r ((N + 1) / 4) with h' | h'
        · rw [min_eq_left h, max_eq_right (by linarith), min_eq_right (by linarith), min_eq_right h']; ring
        · rw [min_eq_left h, max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left h']; ring
    rw [e]; push_cast; exact min_eq_right (by linarith)
  have hj' : (j : ℝ) ≤ 40 := by exact_mod_cast hj
  have l0 : 0 ≤ l := le_trans (by positivity) h0
  conv_rhs => rw [← t h (l0.trans hh) (by linarith), ← t l l0 (by linarith), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← mul_sub]
  have mono : min (1 / 4) (max 0 (l - (m : ℕ) / 4)) ≤ min (1 / 4) (max 0 (h - (m : ℕ) / 4)) := min_le_min le_rfl (max_le_max le_rfl (by linarith))
  rcases lt_or_ge m i with g | g
  · have : (m : ℝ) + 1 ≤ i := by exact_mod_cast g
    rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]; simp
  rcases lt_or_ge m j with g' | g'
  · exact mul_le_mul_of_nonneg_right (hb m g g') (sub_nonneg.2 mono)
  · have : (j : ℝ) ≤ m := by exact_mod_cast g'
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; simp

end SquareCover.Sound

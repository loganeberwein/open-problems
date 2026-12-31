import SquareCover.Sound.Defs

/-! Upper bounds for the mass of a set from bounds of its slices, and the digits of packed sums. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Length of `[b Q, (b+1) Q]` below `r` (`Q = 2^22`). -/
noncomputable def clamp (r : ℝ) (b : ℕ) : ℝ := min 4194304 (max 0 (r - b * 4194304))

theorem clamp_mono (b : ℕ) : Monotone fun r => clamp r b := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl (by linarith))

/-- Mass (in units `2^-24`) below height `r` of a line with densities `v b` on the pieces `b < n`. -/
noncomputable def cumR (v : ℕ → ℕ) (n : ℕ) (r : ℝ) : ℝ := ∑ b ∈ Finset.range n, (v b : ℝ) * clamp r b

theorem cumR_mono (v : ℕ → ℕ) (n : ℕ) : Monotone (cumR v n) := fun _ _ h =>
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (clamp_mono b h) (Nat.cast_nonneg _)

theorem cumR_eq (v : ℕ → ℕ) (n j ρ : ℕ) (hρ : ρ < 4194304) (h0 : ∀ b, n ≤ b → v b = 0) :
    cumR v n ((j * 4194304 + ρ : ℕ) : ℝ) = ((4194304 * ∑ b ∈ Finset.range j, v b + ρ * v j : ℕ) : ℝ) := by
  have hr : (ρ : ℝ) < 4194304 := by exact_mod_cast hρ
  have hr0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have c1 : ∀ b, b < j → clamp ((j * 4194304 + ρ : ℕ) : ℝ) b = 4194304 := by
    intro b hb
    have : (b : ℝ) + 1 ≤ j := by exact_mod_cast hb
    rw [clamp]; push_cast
    rw [max_eq_right (by nlinarith), min_eq_left (by nlinarith)]
  have c2 : clamp ((j * 4194304 + ρ : ℕ) : ℝ) j = ρ := by
    rw [clamp]; push_cast
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  have c3 : ∀ b, j < b → clamp ((j * 4194304 + ρ : ℕ) : ℝ) b = 0 := by
    intro b hb
    have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hb
    rw [clamp]; push_cast
    rw [max_eq_left (by nlinarith), min_eq_right (by norm_num)]
  have e1 : cumR v n ((j * 4194304 + ρ : ℕ) : ℝ) = ∑ b ∈ Finset.range (max n (j + 1)), (v b : ℝ) * clamp ((j * 4194304 + ρ : ℕ) : ℝ) b := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun b _ hb => ?_
    rw [h0 b (by simpa using hb)]; simp
  have e2 : ∑ b ∈ Finset.range (j + 1), (v b : ℝ) * clamp ((j * 4194304 + ρ : ℕ) : ℝ) b
      = ∑ b ∈ Finset.range (max n (j + 1)), (v b : ℝ) * clamp ((j * 4194304 + ρ : ℕ) : ℝ) b := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun b _ hb => ?_
    rw [c3 b (by simpa using hb), mul_zero]
  rw [e1, ← e2, Finset.sum_range_succ, c2, Finset.sum_congr rfl fun b hb => by rw [c1 b (Finset.mem_range.1 hb)]]
  push_cast
  rw [← Finset.sum_mul]; ring

theorem cumR_neg (v : ℕ → ℕ) (n : ℕ) {r : ℝ} (h : r ≤ 0) : cumR v n r = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [clamp, max_eq_left (by nlinarith), min_eq_right (by norm_num), mul_zero]

/-- A slice inside `[l, h]` (units `2^-24`). -/
theorem vol_piece {A : Set ℝ} {l h : ℝ} (b : ℕ) (hA : ∀ y ∈ A, l ≤ y * 16777216 ∧ y * 16777216 ≤ h) :
    volume (A ∩ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) ≤ ENNReal.ofReal ((clamp h b - clamp l b) / 16777216) := by
  have sub : A ∩ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4) ⊆
      Icc ((b * 4194304 + clamp l b) / 16777216) ((b * 4194304 + clamp h b) / 16777216) := by
    rintro y ⟨hy, h1, h2⟩
    obtain ⟨a1, a2⟩ := hA y hy
    constructor
    · rw [div_le_iff₀ (by norm_num), clamp]
      have := min_le_right (4194304 : ℝ) (max 0 (l - b * 4194304))
      rcases max_cases 0 (l - (b : ℝ) * 4194304) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at this ⊢ <;> linarith
    · rw [le_div_iff₀ (by norm_num), clamp]
      have := le_max_right 0 (h - (b : ℝ) * 4194304)
      rcases min_cases (4194304 : ℝ) (max 0 (h - b * 4194304)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  refine (measure_mono sub).trans ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The mass of `S` is at most the sum of bounds for the slices. -/
theorem lineMeasure_le {V : ℕ → ℕ → ℕ} {n W : ℕ} (hW : 0 < W) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (cv ch : ℕ → ℝ)
    (hv : ∀ a ≤ n, ∃ l h : ℝ, l ≤ h ∧ (∀ y, ((a : ℝ) / 4, y) ∈ S → l ≤ y * 16777216 ∧ y * 16777216 ≤ h) ∧
      cumR (V a) n h - cumR (V a) n l ≤ cv a)
    (hh : ∀ a ≤ n, ∃ l h : ℝ, l ≤ h ∧ (∀ x, (x, (a : ℝ) / 4) ∈ S → l ≤ x * 16777216 ∧ x * 16777216 ≤ h) ∧
      cumR (V a) n h - cumR (V a) n l ≤ ch a) :
    lineMeasure V n W S ≤ ENNReal.ofReal ((∑ a ∈ Finset.range (n + 1), (cv a + ch a)) / (W * 16777216)) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have key : ∀ a ≤ n, ∀ (f : ℝ → ℝ × ℝ) (c : ℝ), Measurable f → (∃ l h : ℝ, l ≤ h ∧ (∀ y, f y ∈ S → l ≤ y * 16777216 ∧ y * 16777216 ≤ h) ∧
      cumR (V a) n h - cumR (V a) n l ≤ c) →
      0 ≤ c ∧ ∑ b ∈ Finset.range n, ((V a b : ENNReal) / W) * Measure.map f (volume.restrict (Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4))) S
        ≤ ENNReal.ofReal (c / (W * 16777216)) := by
    intro a _ f c hf ⟨l, h, hlh, hsl, hc⟩
    have h0 : 0 ≤ c := le_trans (sub_nonneg.2 (cumR_mono _ _ hlh)) hc
    refine ⟨h0, ?_⟩
    calc _ ≤ ∑ b ∈ Finset.range n, ENNReal.ofReal ((V a b : ℝ) * (clamp h b - clamp l b) / (W * 16777216)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS)]
          have k := vol_piece b (A := f ⁻¹' S) hsl
          calc _ ≤ ((V a b : ENNReal) / W) * ENNReal.ofReal ((clamp h b - clamp l b) / 16777216) := by gcongr
            _ = ENNReal.ofReal ((V a b : ℝ) / W) * ENNReal.ofReal ((clamp h b - clamp l b) / 16777216) := by
                rw [ENNReal.ofReal_div_of_pos hW', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ = ENNReal.ofReal ((cumR (V a) n h - cumR (V a) n l) / (W * 16777216)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            rw [cumR, cumR, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun b _ => by ring
          · intro b _
            have := clamp_mono b hlh
            have : 0 ≤ clamp h b - clamp l b := sub_nonneg.2 this
            positivity
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  rw [lineMeasure, sum_apply, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_le_sum fun a ha => ?_
    have ha := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    obtain ⟨p1, q1⟩ := key a ha (fun y => ((a : ℝ) / 4, y)) (cv a) (measV _) (hv a ha)
    obtain ⟨p2, q2⟩ := key a ha (fun x => (x, (a : ℝ) / 4)) (ch a) (measH _) (hh a ha)
    rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity), sum_apply]
    refine le_trans (le_of_eq ?_) (add_le_add q1 q2)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [_root_.smul_apply, add_apply, smul_eq_mul, mul_add]; rfl
  · intro a ha
    have ha := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have p1 := (key a ha (fun y => ((a : ℝ) / 4, y)) (cv a) (measV _) (hv a ha)).1
    have p2 := (key a ha (fun x => (x, (a : ℝ) / 4)) (ch a) (measH _) (hh a ha)).1
    positivity

theorem measurable_openSq (z : ℝ × ℝ) (c s : ℝ) : MeasurableSet (openSq 1 z c s) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | |uc z c s p| < 1 / 2} :=
    measurableSet_lt (by unfold uc; fun_prop) measurable_const
  have h2 : MeasurableSet {p : ℝ × ℝ | |vc z c s p| < 1 / 2} :=
    measurableSet_lt (by unfold vc; fun_prop) measurable_const
  exact h1.inter h2

/-! ### Digits of sums -/

theorem dig_zero (i : ℕ) : dig 0 i = 0 := by simp [dig]

theorem dig_add {X Y : ℕ} (h : ∀ i, dig X i + dig Y i < 2 ^ 48) (i : ℕ) : dig (X + Y) i = dig X i + dig Y i := by
  simpa using lemma4b X Y 1 (by simpa using h) i

theorem dig_sum (t : ℕ → ℕ) (B : ℕ) (hB : ∀ j i, dig (t j) i ≤ B) (n : ℕ) (hn : n * B < 2 ^ 48) (i : ℕ) :
    dig (∑ j ∈ Finset.range n, t j) i = ∑ j ∈ Finset.range n, dig (t j) i := by
  revert i
  induction n with
  | zero => intro i; simp [dig_zero]
  | succ n ih =>
    have hn' : n * B < 2 ^ 48 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ n)) hn
    have bd : ∀ i, ∑ j ∈ Finset.range n, dig (t j) i ≤ n * B := fun i =>
      (Finset.sum_le_card_nsmul _ _ B fun j _ => hB j i).trans (by simp)
    intro i
    rw [Finset.sum_range_succ, Finset.sum_range_succ, dig_add, ih hn']
    intro i
    rw [ih hn' i]
    have := bd i; have := hB n i
    nlinarith

end SquareCover.Sound

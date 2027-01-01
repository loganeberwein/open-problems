import SquareCover.Sound.AffReduce
import SquareCover.Sound.Block

/-! Gluing the kernel theorems of the second-order checker. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- The bound on a box, tilts `≥ 1/16`. -/
def BoxR (M : ℕ → GM) (W lim x y w v ta tb : ℕ) : Prop :=
  ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → GoodW M W lim X Y τ

/-- The bound on a box, tilts `≤ 1/16`. -/
def BoxS (M : ℕ → GM) (W lim : ℕ) (kx ky : Bool) (x y w v ta tb : ℕ) : Prop :=
  ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → Far kx X τ → Far ky Y τ → GoodW M W lim (scaled kx X τ) (scaled ky Y τ) τ

variable {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} {kx ky : Bool} {x y w v ta tb a b m h : ℕ}

theorem PackAff.boxR (hT : PackAff T M W lim l) (hW : 0 < W) {f c : ℕ} {k : ℕ → Bool} (h : Aff.run (Aff.boxR T) f x y w v ta tb c k = true)
    (hh : w ≤ x ∧ v ≤ y ∧ ta < tb ∧ x + w ≤ 2097152 ∧ y + v ≤ 2097152 ∧ tb ≤ 442368 ∧ (ta + tb) % 2 = 0 ∧ 65536 ≤ ta) : BoxR M W lim x y w v ta tb :=
  runR_good hW hT hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2 h

theorem PackAff.boxS (hT : PackAff T M W lim l) (hW : 0 < W) {f c : ℕ} {k : ℕ → Bool} (h : Aff.run (Aff.boxS T kx ky) f x y w v ta tb c k = true)
    (hh : w ≤ x ∧ v ≤ y ∧ ta < tb ∧ x + w ≤ cond kx 9437184 4194304 ∧ y + v ≤ cond ky 9437184 4194304 ∧ tb ≤ 65536 ∧ (ta + tb) % 2 = 0) :
    BoxS M W lim kx ky x y w v ta tb :=
  runS_good hW hT kx ky hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2 h

theorem BoxR.t (A : BoxR M W lim x y w v ta m) (B : BoxR M W lim x y w v m tb) : BoxR M W lim x y w v ta tb :=
  fun X Y τ h1 h2 h3 => (icc_glue h3).elim (A X Y τ h1 h2) (B X Y τ h1 h2)
theorem BoxR.sx (A : BoxR M W lim a y h v ta tb) (B : BoxR M W lim b y h v ta tb) (hh : a + h = x ∧ x + h = b ∧ w = 2 * h) :
    BoxR M W lim x y w v ta tb := by
  obtain ⟨g1, g2, rfl⟩ := hh
  exact fun X Y τ h1 h2 h3 => (in_glue ⟨g1, g2⟩ h1).elim (fun q => A X Y τ q h2 h3) (fun q => B X Y τ q h2 h3)
theorem BoxR.sy (A : BoxR M W lim x a w h ta tb) (B : BoxR M W lim x b w h ta tb) (hh : a + h = y ∧ y + h = b ∧ v = 2 * h) :
    BoxR M W lim x y w v ta tb := by
  obtain ⟨g1, g2, rfl⟩ := hh
  exact fun X Y τ h1 h2 h3 => (in_glue ⟨g1, g2⟩ h2).elim (fun q => A X Y τ h1 q h3) (fun q => B X Y τ h1 q h3)
theorem BoxS.t (A : BoxS M W lim kx ky x y w v ta m) (B : BoxS M W lim kx ky x y w v m tb) : BoxS M W lim kx ky x y w v ta tb :=
  fun X Y τ h1 h2 h3 => (icc_glue h3).elim (A X Y τ h1 h2) (B X Y τ h1 h2)
theorem BoxS.sx (A : BoxS M W lim kx ky a y h v ta tb) (B : BoxS M W lim kx ky b y h v ta tb) (hh : a + h = x ∧ x + h = b ∧ w = 2 * h) :
    BoxS M W lim kx ky x y w v ta tb := by
  obtain ⟨g1, g2, rfl⟩ := hh
  exact fun X Y τ h1 h2 h3 => (in_glue ⟨g1, g2⟩ h1).elim (fun q => A X Y τ q h2 h3) (fun q => B X Y τ q h2 h3)
theorem BoxS.sy (A : BoxS M W lim kx ky x a w h ta tb) (B : BoxS M W lim kx ky x b w h ta tb) (hh : a + h = y ∧ y + h = b ∧ v = 2 * h) :
    BoxS M W lim kx ky x y w v ta tb := by
  obtain ⟨g1, g2, rfl⟩ := hh
  exact fun X Y τ h1 h2 h3 => (in_glue ⟨g1, g2⟩ h2).elim (fun q => A X Y τ h1 q h3) (fun q => B X Y τ h1 q h3)

/-- The four families of roots; small tilts from `8192 j₀` on. -/
structure ARoots (M : ℕ → GM) (W lim j₀ : ℕ) : Prop where
  r : ∀ j < 46, ∀ a < 2, ∀ b < 2, BoxR M W lim (524288 * (2 * a + 1)) (524288 * (2 * b + 1)) 524288 524288 (65536 + 8192 * j) (65536 + 8192 * (j + 1))
  s00 : ∀ j < 8, j₀ ≤ j → ∀ a < 2, ∀ b < 2, BoxS M W lim false false (524288 * (2 * a + 1)) (524288 * (2 * b + 1)) 524288 524288 (8192 * j) (8192 * (j + 1))
  s10 : ∀ j < 8, j₀ ≤ j → ∀ a < 2, ∀ b < 4, BoxS M W lim true false (2359296 * (2 * a + 1)) (524288 * (2 * b + 1)) 2359296 524288 (8192 * j) (8192 * (j + 1))
  s11 : ∀ j < 8, j₀ ≤ j → ∀ a < 2, ∀ b < 2, BoxS M W lim true true (2359296 * (2 * a + 1)) (2359296 * (2 * b + 1)) 2359296 2359296 (8192 * j) (8192 * (j + 1))

/-- A point of `[0, 2 w N]` lies in one of the `N` boxes of half width `w`. -/
theorem in_part {w N : ℕ} (hw : 0 < w) (hN : 0 < N) {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 2 * w * N) : ∃ a < N, In (w * (2 * a + 1)) w X := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rcases h1.eq_or_lt with c | c
  · refine ⟨N - 1, by omega, ?_⟩
    have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
    unfold In; push_cast; rw [this, c]; constructor <;> nlinarith
  · have g0 : 0 ≤ X / (2 * w) := by positivity
    have a := Nat.floor_le g0
    have b := Nat.lt_floor_add_one (X / (2 * w))
    rw [le_div_iff₀ (by positivity)] at a
    rw [div_lt_iff₀ (by positivity)] at b
    refine ⟨⌊X / (2 * w)⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt g0, div_lt_iff₀ (by positivity)]; linarith
    · unfold In; push_cast; constructor <;> nlinarith

theorem icc_part {t₀ d N : ℕ} (hd : 0 < d) (hN : 0 < N) {τ : ℝ} (h0 : t₀ ≤ τ) (h1 : τ ≤ t₀ + d * N) :
    ∃ j < N, τ ∈ Icc ((t₀ + d * j : ℕ) : ℝ) ((t₀ + d * (j + 1) : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases h1.eq_or_lt with c | c
  · refine ⟨N - 1, by omega, ?_⟩
    have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
    push_cast; rw [this, c]; constructor <;> nlinarith
  · have g0 : 0 ≤ (τ - t₀) / d := div_nonneg (by linarith) hd'.le
    have a := Nat.floor_le g0
    have b := Nat.lt_floor_add_one ((τ - t₀) / d)
    rw [le_div_iff₀ hd'] at a
    rw [div_lt_iff₀ hd'] at b
    refine ⟨⌊(τ - t₀) / d⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt g0, div_lt_iff₀ hd']; linarith
    · push_cast; constructor <;> nlinarith

/-- **From the roots to all centres in the window**, for tilts `≥ 8192 j₀`. -/
theorem ARoots.all {E : PM} {W lim j₀ : ℕ} (R : ARoots E.wins W lim j₀) (g : j₀ < 8) {τ : ℝ} (h0 : (8192 * j₀ : ℝ) ≤ τ) (t1 : τ ≤ 442368)
    {z : ℝ × ℝ} (hx : -(3 / 4) < z.1 ∧ z.1 < 23 / 4) (hy : -(3 / 4) < z.2 ∧ z.2 < 23 / 4) :
    E.measure W (openSq 1 z (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20)))) ≤ ENNReal.ofReal (1 + lim / (W * 16777216)) := by
  have t0 : 0 ≤ τ := le_trans (by positivity) h0
  have sm : τ ≤ 65536 → ∃ j < 8, j₀ ≤ j ∧ τ ∈ Icc ((8192 * j : ℕ) : ℝ) ((8192 * (j + 1) : ℕ) : ℝ) := by
    intro ht
    obtain ⟨j, hj, hh⟩ := icc_part (t₀ := 0) (d := 8192) (N := 8) (by norm_num) (by norm_num) (by simpa using t0) (by push_cast; linarith)
    rw [zero_add, zero_add] at hh
    rcases le_or_gt j₀ j with c | c
    · exact ⟨j, hj, c, hh⟩
    · -- then `τ = 8192 (j+1) = 8192 j₀`, unless this is the end of the range
      have c1 : ((8192 * (j + 1) : ℕ) : ℝ) ≤ 8192 * j₀ := by push_cast; have : ((j + 1 : ℕ) : ℝ) ≤ j₀ := by exact_mod_cast c
                                                             push_cast at this; linarith
      have e : τ = 8192 * j₀ := le_antisymm (hh.2.trans c1) h0
      exact ⟨j₀, g, le_rfl, by rw [e]; push_cast; constructor <;> linarith⟩
  refine all_offsets E t0 t1 ?_ ?_ ?_ ?_ hx hy
  · intro ht X Y hX hY
    obtain ⟨j, hj, hh⟩ := icc_part (t₀ := 65536) (d := 8192) (N := 46) (by norm_num) (by norm_num) (by simpa using ht) (by push_cast; linarith)
    obtain ⟨a, ha, h1⟩ := in_part (w := 524288) (N := 2) (by norm_num) (by norm_num) hX.1 (by push_cast; linarith [hX.2])
    obtain ⟨b, hb, h2⟩ := in_part (w := 524288) (N := 2) (by norm_num) (by norm_num) hY.1 (by push_cast; linarith [hY.2])
    exact R.r j hj a ha b hb X Y τ h1 h2 hh
  · intro ht X Y hX hY
    obtain ⟨j, hj, hj', hh⟩ := sm ht
    obtain ⟨a, ha, h1⟩ := in_part (w := 2359296) (N := 2) (by norm_num) (by norm_num) hX.1 (by push_cast; linarith [hX.2])
    obtain ⟨b, hb, h2⟩ := in_part (w := 2359296) (N := 2) (by norm_num) (by norm_num) hY.1 (by push_cast; linarith [hY.2])
    exact R.s11 j hj hj' a ha b hb X Y τ h1 h2 hh (.inl rfl) (.inl rfl)
  · intro ht X Y hX hY hf
    obtain ⟨j, hj, hj', hh⟩ := sm ht
    obtain ⟨a, ha, h1⟩ := in_part (w := 2359296) (N := 2) (by norm_num) (by norm_num) hX.1 (by push_cast; linarith [hX.2])
    obtain ⟨b, hb, h2⟩ := in_part (w := 524288) (N := 4) (by norm_num) (by norm_num) hY.1 (by push_cast; linarith [hY.2])
    exact R.s10 j hj hj' a ha b hb X Y τ h1 h2 hh (.inl rfl) hf
  · intro ht X Y hX hY hf hf'
    obtain ⟨j, hj, hj', hh⟩ := sm ht
    obtain ⟨a, ha, h1⟩ := in_part (w := 524288) (N := 2) (by norm_num) (by norm_num) hX.1 (by push_cast; linarith [hX.2])
    obtain ⟨b, hb, h2⟩ := in_part (w := 524288) (N := 2) (by norm_num) (by norm_num) hY.1 (by push_cast; linarith [hY.2])
    exact R.s00 j hj hj' a ha b hb X Y τ h1 h2 hh hf hf'

end SquareCover.Sound

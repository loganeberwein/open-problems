import SquareCover.Sound.AffMass

/-! `S(k² + 3) = k` for `k ≥ 10` from the root boxes of the two kernel checks and the bound for tiny tilts on a side. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

theorem tsum_ge (f : ℤ → ℤ → ENNReal) (N N' : ℕ) : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N', f a b ≤ ∑' p : ℤ × ℤ, f p.1 p.2 := by
  classical
  let φ : ℕ × ℕ ↪ ℤ × ℤ := ⟨fun p => ((p.1 : ℤ), (p.2 : ℤ)), fun p q e => by
    simp only [Prod.mk.injEq, Nat.cast_inj] at e; exact Prod.ext e.1 e.2⟩
  have h := sum_le_tsum (f := fun p : ℤ × ℤ => f p.1 p.2) ((Finset.range N ×ˢ Finset.range N').map φ)
  rw [Finset.sum_map, Finset.sum_product] at h
  exact h

theorem quart_vol (b : ℤ) : volume (quart b) = ENNReal.ofReal (1 / 4) := by
  unfold quart; rw [Real.volume_Ioo]; congr 1; ring

theorem mass_box {k : ℕ} (hk : 10 ≤ k) : ENNReal.ofReal ((k : ℝ) ^ 2 + 26671 / 8000) ≤ (boxM (4 * k)).measure 10000 (SquareCover.box (k : ℝ)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 8 := ⟨k - 8, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 32 + 4 * t := ⟨_, rfl⟩
  have hNz : ((4 * ((t + 8 : ℕ) : ℤ)) : ℤ) = (N : ℤ) := by rw [hN]; push_cast; ring
  have hNr : (N : ℝ) / 4 = ((t + 8 : ℕ) : ℝ) := by rw [hN]; push_cast; ring
  rw [hNz, PM.measure_apply _ _ (measBox _)]
  have ins : ∀ b ∈ Finset.range N, ∀ x ∈ quart (b : ℤ), 0 ≤ x ∧ x ≤ ((t + 8 : ℕ) : ℝ) := fun b hb x hx => by
    have h1 : (b : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hb
    have h2 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have hx1 := hx.1; have hx2 := hx.2
    push_cast at hx1 hx2
    rw [← hNr]; constructor <;> linarith
  have inl : ∀ a ∈ Finset.range (N + 1), 0 ≤ (((a : ℕ) : ℤ) : ℝ) / 4 ∧ (((a : ℕ) : ℤ) : ℝ) / 4 ≤ ((t + 8 : ℕ) : ℝ) := fun a ha => by
    have h1 : (a : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    rw [← hNr]; push_cast; constructor <;> linarith
  have term : ∀ (m : ℕ) (v : ℝ), 0 ≤ v → ((m : ENNReal) / ((10000 : ℕ) : ENNReal)) * ENNReal.ofReal v = ENNReal.ofReal ((m : ℝ) * v / 10000) := fun m v hv => by
    rw [show (m : ℝ) * v / 10000 = ((m : ℝ) / 10000) * v by ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  have f1 : ∀ a : ℕ, a < N → fo (N : ℤ) a = ((foN N a : ℕ) : ℤ) := fun a ha => by unfold fo foN; split_ifs <;> omega
  have f2 : ∀ a : ℕ, a < N + 1 → fl (N : ℤ) a = ((flN N a : ℕ) : ℤ) := fun a ha => by unfold fl flN; split_ifs <;> omega
  have A := tsum_ge (fun a b => (((boxM N).rho a b : ENNReal) / ((10000 : ℕ) : ENNReal)) * volume (SquareCover.box ((t + 8 : ℕ) : ℝ) ∩ quart a ×ˢ quart b)) N N
  have B := tsum_ge (fun a b => (((boxM N).V a b : ENNReal) / ((10000 : ℕ) : ENNReal)) * lv (SquareCover.box ((t + 8 : ℕ) : ℝ)) a b) (N + 1) N
  have C := tsum_ge (fun a b => (((boxM N).H a b : ENNReal) / ((10000 : ℕ) : ENNReal)) * lh (SquareCover.box ((t + 8 : ℕ) : ℝ)) a b) (N + 1) N
  have eA : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (((boxM N).rho a b : ENNReal) / ((10000 : ℕ) : ENNReal)) * volume (SquareCover.box ((t + 8 : ℕ) : ℝ) ∩ quart a ×ˢ quart b) =
      ENNReal.ofReal (∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (cr (foN N a) (foN N b) : ℝ) * (1 / 16) / 10000) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
    refine Finset.sum_congr rfl fun b hb => ?_
    have e : SquareCover.box ((t + 8 : ℕ) : ℝ) ∩ quart a ×ˢ quart b = quart a ×ˢ quart b :=
      inter_eq_right.2 fun p hp => ⟨ins a ha _ hp.1, ins b hb _ hp.2⟩
    have r : (boxM N).rho a b = cr (foN N a) (foN N b) := by
      show cornerM.rho (fo N a) (fo N b) = _
      rw [f1 a (Finset.mem_range.1 ha), f1 b (Finset.mem_range.1 hb), corner_rho_nn (Int.natCast_nonneg _) (Int.natCast_nonneg _)]; rfl
    rw [e, r, Measure.volume_eq_prod, Measure.prod_prod, quart_vol, quart_vol, ← ENNReal.ofReal_mul (by norm_num), show (1 : ℝ) / 4 * (1 / 4) = 1 / 16 by norm_num,
      term _ _ (by norm_num)]
  have eL : ∀ a ∈ Finset.range (N + 1), ∀ b ∈ Finset.range N, cornerM.H (fl N a) (fo N b) = cl (flN N a) (foN N b) := fun a ha b hb => by
    rw [f2 a (Finset.mem_range.1 ha), f1 b (Finset.mem_range.1 hb), corner_H_nn (Int.natCast_nonneg _) (Int.natCast_nonneg _)]; rfl
  have eB : ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range N, (((boxM N).V a b : ENNReal) / ((10000 : ℕ) : ENNReal)) * lv (SquareCover.box ((t + 8 : ℕ) : ℝ)) a b =
      ENNReal.ofReal (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range N, (cl (flN N a) (foN N b) : ℝ) * (1 / 4) / 10000) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
    refine Finset.sum_congr rfl fun b hb => ?_
    have e : lv (SquareCover.box ((t + 8 : ℕ) : ℝ)) a b = ENNReal.ofReal (1 / 4) := by
      unfold lv
      rw [inter_eq_right.2 fun y hy => (⟨inl a ha, ins b hb _ hy⟩ : (((a : ℤ) : ℝ) / 4, y) ∈ SquareCover.box ((t + 8 : ℕ) : ℝ)), quart_vol]
    have r : (boxM N).V a b = cl (flN N a) (foN N b) := eL a ha b hb
    rw [e, r, term _ _ (by norm_num)]
  have eC : ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range N, (((boxM N).H a b : ENNReal) / ((10000 : ℕ) : ENNReal)) * lh (SquareCover.box ((t + 8 : ℕ) : ℝ)) a b =
      ENNReal.ofReal (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range N, (cl (flN N a) (foN N b) : ℝ) * (1 / 4) / 10000) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
    refine Finset.sum_congr rfl fun b hb => ?_
    have e : lh (SquareCover.box ((t + 8 : ℕ) : ℝ)) a b = ENNReal.ofReal (1 / 4) := by
      unfold lh
      rw [inter_eq_right.2 fun y hy => (⟨ins b hb _ hy, inl a ha⟩ : (y, ((a : ℤ) : ℝ) / 4) ∈ SquareCover.box ((t + 8 : ℕ) : ℝ)), quart_vol]
    have r : (boxM N).H a b = cl (flN N a) (foN N b) := eL a ha b hb
    rw [e, r, term _ _ (by norm_num)]
  rw [eA] at A
  rw [eB] at B
  rw [eC] at C
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add A B) C)
  have p1 : 0 ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (cr (foN N a) (foN N b) : ℝ) * (1 / 16) / 10000 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  have p2 : 0 ≤ ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range N, (cl (flN N a) (foN N b) : ℝ) * (1 / 4) / 10000 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by positivity
  rw [← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add (add_nonneg p1 p2) p2]
  congr 1
  have T := box_total t
  rw [← hN] at T
  have T : (((∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, cr (foN N a) (foN N b)) + 8 * ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range N, cl (flN N a) (foN N b) : ℕ) : ℝ) =
      ((160000 * (t + 8) ^ 2 + 533420 : ℕ) : ℝ) := congrArg _ T
  push_cast at T
  simp only [← Finset.sum_div, ← Finset.sum_mul]
  push_cast
  linarith

/-! ### Symmetry of the box -/

theorem box_flip {k : ℕ} (z : ℝ × ℝ) (c s : ℝ) : (boxM (4 * k)).measure 10000 (openSq 1 z c s) = (boxM (4 * k)).measure 10000 (openSq 1 ((k : ℝ) - z.1, z.2) (-c) s) := by
  rw [PM.flip_sq _ (4 * k), boxM_flip (by omega), show (((4 * k : ℤ) : ℤ) : ℝ) / 4 = k by push_cast; ring]
theorem box_swap {k : ℕ} (z : ℝ × ℝ) (c s : ℝ) : (boxM (4 * k)).measure 10000 (openSq 1 z c s) = (boxM (4 * k)).measure 10000 (openSq 1 (z.2, z.1) s c) := by
  rw [PM.swap_sq, boxM_swap]
theorem mem_flip {K : ℝ} {z p : ℝ × ℝ} {c s : ℝ} : p ∈ openSq 1 (K - z.1, z.2) (-c) s ↔ (K - p.1, p.2) ∈ openSq 1 z c s := by
  have e1 : uc z c s (K - p.1, p.2) = uc (K - z.1, z.2) (-c) s p := by unfold uc; ring
  have e2 : vc z c s (K - p.1, p.2) = -vc (K - z.1, z.2) (-c) s p := by unfold vc; ring
  simp only [openSq, mem_ofPred_eq, e1, e2, abs_neg]
theorem mem_swap {z p : ℝ × ℝ} {c s : ℝ} : p ∈ openSq 1 (z.2, z.1) s c ↔ (p.2, p.1) ∈ openSq 1 z c s := by
  have e1 : uc z c s (p.2, p.1) = uc (z.2, z.1) s c p := by unfold uc; ring
  have e2 : vc z c s (p.2, p.1) = -vc (z.2, z.1) s c p := by unfold vc; ring
  simp only [openSq, mem_ofPred_eq, e1, e2, abs_neg]

theorem inPatch_flip {K : ℝ} {p : ℝ × ℝ} (h : InPatch K (K - p.1, p.2)) : InPatch K p := by
  obtain ⟨a, b⟩ := h
  refine ⟨?_, b⟩
  simp only at a
  rcases a with a | a
  · exact .inr ⟨by linarith [a.2], by linarith [a.1]⟩
  · exact .inl ⟨by linarith [a.2], by linarith [a.1]⟩

theorem inPatch_iff {K : ℝ} {p : ℝ × ℝ} : p ∈ C3.patches K ↔ InPatch K p := by
  constructor
  · rintro ⟨σ, τ, a, b⟩
    refine ⟨?_, ?_⟩
    · cases σ <;> simp only [Layer.refl, Bool.cond_true, Bool.cond_false, mem_Icc] at a
      · exact .inl a
      · exact .inr ⟨by linarith [a.2], by linarith [a.1]⟩
    · cases τ <;> simp only [Layer.refl, Bool.cond_true, Bool.cond_false, mem_Icc] at b
      · exact .inl b
      · exact .inr ⟨by linarith [b.2], by linarith [b.1]⟩
  · have one : ∀ x : ℝ, (0 ≤ x ∧ x ≤ 4 ∨ K - 4 ≤ x ∧ x ≤ K) → ∃ σ : Bool, Layer.refl σ K x ∈ Icc (0 : ℝ) 4 := fun x h => by
      rcases h with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, by simp only [Layer.refl, Bool.cond_true, mem_Icc]; constructor <;> linarith [h.1, h.2]⟩
    rintro ⟨a, b⟩
    obtain ⟨σ, h⟩ := one _ a
    obtain ⟨τ, h'⟩ := one _ b
    exact ⟨σ, τ, h, h'⟩

/-- **Squares off the corner patches.** -/
theorem box_side (R : ARoots sideM.wins 10000 0 2) (T : SideTiny) {k : ℕ} (hk : 10 ≤ k) (z : ℝ × ℝ) (c s : ℝ) (h1 : c ^ 2 + s ^ 2 = 1)
    (hd : ∀ q ∈ openSq 1 z c s, ¬ InPatch (k : ℝ) q) : (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ 1 := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have ek : (((4 * k : ℤ) : ℤ) : ℝ) / 4 = k := by push_cast; ring
  -- bottom
  have bot : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → (∀ q ∈ openSq 1 z c s, ¬ InPatch (k : ℝ) q) →
      (∃ p ∈ openSq 1 z c s, (0 ≤ p.1 ∧ p.1 ≤ k) ∧ 0 ≤ p.2 ∧ p.2 < 3) → (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ 1 := by
    rintro z c s h1 hd ⟨p, hp, h2, h3⟩
    rw [side_local (n := 4 * k) (by omega) (by omega) _ h1 hp (by rw [ek]; exact hd) (by rw [ek]; exact h2) h3]
    have r := sq_reach h1 hp
    refine side_all R T h1 ⟨?_, ?_⟩
    · by_contra g; push Not at g; nlinarith [sq_nonneg (p.1 - z.1)]
    · by_contra g; push Not at g; nlinarith [sq_nonneg (p.1 - z.1)]
  have left : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → (∀ q ∈ openSq 1 z c s, ¬ InPatch (k : ℝ) q) →
      (∃ p ∈ openSq 1 z c s, (0 ≤ p.2 ∧ p.2 ≤ k) ∧ 0 ≤ p.1 ∧ p.1 < 3) → (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ 1 := by
    rintro z c s h1 hd ⟨p, hp, h2, h3⟩
    rw [box_swap]
    exact bot _ s c (by linarith) (fun q hq hP => hd _ (mem_swap.1 hq) ⟨hP.2, hP.1⟩) ⟨(p.2, p.1), mem_swap.2 hp, h2, h3⟩
  have right : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → (∀ q ∈ openSq 1 z c s, ¬ InPatch (k : ℝ) q) →
      (∃ p ∈ openSq 1 z c s, (0 ≤ p.2 ∧ p.2 ≤ k) ∧ k - 3 < p.1 ∧ p.1 ≤ k) → (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ 1 := by
    rintro z c s h1 hd ⟨p, hp, h2, h3⟩
    rw [box_flip]
    refine left _ (-c) s (by linarith [neg_sq c]) (fun q hq hP => hd _ (mem_flip.1 hq) (inPatch_flip ?_)) ⟨((k : ℝ) - p.1, p.2), mem_flip.2 ?_, h2, ?_⟩
    · simp only [sub_sub_cancel]; exact hP
    · simp only [sub_sub_cancel]; exact hp
    · simp only; constructor <;> linarith [h3.1, h3.2]
  have top : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → (∀ q ∈ openSq 1 z c s, ¬ InPatch (k : ℝ) q) →
      (∃ p ∈ openSq 1 z c s, (0 ≤ p.1 ∧ p.1 ≤ k) ∧ k - 3 < p.2 ∧ p.2 ≤ k) → (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ 1 := by
    rintro z c s h1 hd ⟨p, hp, h2, h3⟩
    rw [box_swap]
    exact right _ s c (by linarith) (fun q hq hP => hd _ (mem_swap.1 hq) ⟨hP.2, hP.1⟩) ⟨(p.2, p.1), mem_swap.2 hp, h2, h3⟩
  by_cases a1 : ∃ p ∈ openSq 1 z c s, (0 ≤ p.1 ∧ p.1 ≤ k) ∧ 0 ≤ p.2 ∧ p.2 < 3
  · exact bot z c s h1 hd a1
  by_cases a2 : ∃ p ∈ openSq 1 z c s, (0 ≤ p.2 ∧ p.2 ≤ k) ∧ 0 ≤ p.1 ∧ p.1 < 3
  · exact left z c s h1 hd a2
  by_cases a3 : ∃ p ∈ openSq 1 z c s, (0 ≤ p.2 ∧ p.2 ≤ k) ∧ k - 3 < p.1 ∧ p.1 ≤ k
  · exact right z c s h1 hd a3
  by_cases a4 : ∃ p ∈ openSq 1 z c s, (0 ≤ p.1 ∧ p.1 ≤ k) ∧ k - 3 < p.2 ∧ p.2 ≤ k
  · exact top z c s h1 hd a4
  refine (inner_local (n := 4 * k) (by omega) (by omega) 10000 h1 (by rw [ek]; exact hd) (by
    rw [ek]; intro q hq b1 b2 b3 b4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra g <;> push Not at g
    · exact a2 ⟨q, hq, ⟨b3, b4⟩, b1, g⟩
    · exact a3 ⟨q, hq, ⟨b3, b4⟩, g, b2⟩
    · exact a1 ⟨q, hq, ⟨b1, b2⟩, b3, g⟩
    · exact a4 ⟨q, hq, ⟨b1, b2⟩, g, b4⟩)).trans (side_all R T h1 ?_)
  have f1 := Int.floor_le (4 * z.2)
  have f2 := Int.lt_floor_add_one (4 * z.2)
  simp only; push_cast; constructor <;> linarith

/-- **Squares that meet a corner patch.** -/
theorem box_corner {lim : ℕ} (R : ARoots cornerM.wins 10000 lim 0) {k : ℕ} (hk : 10 ≤ k) (z : ℝ × ℝ) (c s : ℝ) (h1 : c ^ 2 + s ^ 2 = 1)
    (hd : ∃ q ∈ openSq 1 z c s, InPatch (k : ℝ) q) : (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ ENNReal.ofReal (1 + lim / (10000 * 16777216)) := by
  have c00 : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → (∃ p ∈ openSq 1 z c s, (0 ≤ p.1 ∧ p.1 ≤ 4) ∧ 0 ≤ p.2 ∧ p.2 ≤ 4) →
      (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ ENNReal.ofReal (1 + lim / (10000 * 16777216)) := by
    rintro z c s h1 ⟨p, hp, h2, h3⟩
    rw [corner_local (n := 4 * k) (by omega) (by omega) _ h1 hp h2.2 h3.2]
    have r := sq_reach h1 hp
    refine corner_all R h1 ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> by_contra g <;> push Not at g <;> nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]
  have c10 : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → (∃ p ∈ openSq 1 z c s, (0 ≤ p.1 ∧ p.1 ≤ 4 ∨ k - 4 ≤ p.1 ∧ p.1 ≤ k) ∧ 0 ≤ p.2 ∧ p.2 ≤ 4) →
      (boxM (4 * k)).measure 10000 (openSq 1 z c s) ≤ ENNReal.ofReal (1 + lim / (10000 * 16777216)) := by
    rintro z c s h1 ⟨p, hp, h2 | h2, h3⟩
    · exact c00 z c s h1 ⟨p, hp, h2, h3⟩
    · rw [box_flip]
      refine c00 _ (-c) s (by linarith [neg_sq c]) ⟨((k : ℝ) - p.1, p.2), mem_flip.2 (by simp only [sub_sub_cancel]; exact hp), ?_, h3⟩
      simp only; constructor <;> linarith [h2.1, h2.2]
  obtain ⟨p, hp, h2, h3⟩ := hd
  rcases h3 with h3 | h3
  · exact c10 z c s h1 ⟨p, hp, h2, h3⟩
  · -- turn the top to the left, then to the right side
    rw [box_swap, box_flip, box_swap]
    refine c10 _ c (-s) (by linarith [neg_sq s]) ⟨(p.1, (k : ℝ) - p.2), mem_swap.2 (mem_flip.2 ?_), h2, ?_⟩
    · simp only [sub_sub_cancel]; exact mem_swap.2 hp
    · simp only; constructor <;> linarith [h3.1, h3.2]

/-- **S(k² + 3) = k for all `k ≥ 10`**, from the root boxes and the tiny tilts. -/
theorem cover_bound_large (Rc : ARoots cornerM.wins 10000 451307110 0) (Rs : ARoots sideM.wins 10000 0 2) (T : SideTiny)
    (k : ℕ) (hk : 10 ≤ k) {L : ℝ} (hL : (k : ℝ) < L) : ¬ Covers (k ^ 2 + 3) (SquareCover.box L) := by
  have e0 : (1 : ENNReal) + ENNReal.ofReal (((451307110 : ℕ) : ℝ) / (10000 * 16777216)) = ENNReal.ofReal (1 + ((451307110 : ℕ) : ℝ) / (10000 * 16777216)) := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
  refine C3.tolerant_principle ((boxM (4 * k)).measure 10000) k (k ^ 2 + 3) 124 L (ENNReal.ofReal (((451307110 : ℕ) : ℝ) / (10000 * 16777216))) (by omega) hL (by omega) ?_ ?_ ?_
  · intro z c s h1 hd
    exact box_side Rs T hk z c s h1 fun q hq hP => disjoint_left.1 hd hq (inPatch_iff.2 hP)
  · intro z c s h1
    by_cases h : ∃ q ∈ openSq 1 z c s, InPatch (k : ℝ) q
    · rw [e0]; exact box_corner Rc hk z c s h1 h
    · push Not at h
      exact (box_side Rs T hk z c s h1 h).trans (le_add_of_nonneg_right zero_le)
  · refine lt_of_lt_of_le ?_ (mass_box hk)
    have e1 : ((k ^ 2 + 3 : ℕ) : ENNReal) + ((124 : ℕ) : ENNReal) * ENNReal.ofReal (((451307110 : ℕ) : ℝ) / (10000 * 16777216)) =
        ENNReal.ofReal (((k ^ 2 + 3 : ℕ) : ℝ) + ((124 : ℕ) : ℝ) * (((451307110 : ℕ) : ℝ) / (10000 * 16777216))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [e1]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    push_cast; norm_num; linarith

end SquareCover.Sound

import SquareCover.Sound.AffAreas
import SquareCover.Sound.Slices

/-! Grid measures with areas and lines, the packed tables of the second-order checker, and the last comparison. -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

/-- Densities (times `W`): `rho a b` on the cell `[a/4,(a+1)/4] × [b/4,(b+1)/4]`, `V a b` on piece `b` of the line `x = a/4`,
`H a b` on piece `b` of the line `y = a/4`; `a, b < 40`. -/
structure GM where
  rho : ℕ → ℕ → ℕ
  V : ℕ → ℕ → ℕ
  H : ℕ → ℕ → ℕ

noncomputable def GM.measure (M : GM) (W : ℕ) : Measure (ℝ × ℝ) := ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40,
  (((M.rho a b : ENNReal) / W) • volume.restrict (cellR a b) + ((M.V a b : ENNReal) / W) • segV a b + ((M.H a b : ENNReal) / W) • segH a b)

theorem GM.measure_apply (M : GM) (W : ℕ) (S : Set (ℝ × ℝ)) : M.measure W S = ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40,
    (((M.rho a b : ENNReal) / W) * volume.restrict (cellR a b) S + ((M.V a b : ENNReal) / W) * segV a b S + ((M.H a b : ENNReal) / W) * segH a b S) := by
  rw [GM.measure, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_apply, add_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- One line. -/
theorem row_le {v : ℕ → ℕ} {n W : ℕ} (hW : 0 < W) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (f : ℝ → ℝ × ℝ) (c : ℝ) (hf : Measurable f)
    (h : ∃ l h : ℝ, l ≤ h ∧ (∀ y, f y ∈ S → l ≤ y * 16777216 ∧ y * 16777216 ≤ h) ∧ cumR v n h - cumR v n l ≤ c) :
    0 ≤ c ∧ ∑ b ∈ Finset.range n, ((v b : ENNReal) / W) * Measure.map f (volume.restrict (Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4))) S
      ≤ ENNReal.ofReal (c / (W * 16777216)) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨l, h, hlh, hsl, hc⟩ := h
  have h0 : 0 ≤ c := le_trans (sub_nonneg.2 (cumR_mono _ _ hlh)) hc
  refine ⟨h0, ?_⟩
  calc _ ≤ ∑ b ∈ Finset.range n, ENNReal.ofReal ((v b : ℝ) * (clamp h b - clamp l b) / (W * 16777216)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS)]
        have k := vol_piece b (A := f ⁻¹' S) hsl
        calc _ ≤ ((v b : ENNReal) / W) * ENNReal.ofReal ((clamp h b - clamp l b) / 16777216) := by gcongr
          _ = ENNReal.ofReal ((v b : ℝ) / W) * ENNReal.ofReal ((clamp h b - clamp l b) / 16777216) := by
              rw [ENNReal.ofReal_div_of_pos hW', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    _ = ENNReal.ofReal ((cumR v n h - cumR v n l) / (W * 16777216)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1
          rw [cumR, cumR, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun b _ => by ring
        · intro b _
          have := clamp_mono b hlh
          have : 0 ≤ clamp h b - clamp l b := sub_nonneg.2 this
          positivity
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

theorem gm_le {M : GM} {W : ℕ} (hW : 0 < W) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (fS : volume S ≠ ⊤) (cv ch : ℕ → ℝ) (ca : ℝ)
    (hv : ∀ a : ℕ, a < 40 → ∃ l h : ℝ, l ≤ h ∧ (∀ y, ((a : ℝ) / 4, y) ∈ S → l ≤ y * 16777216 ∧ y * 16777216 ≤ h) ∧ cumR (M.V a) 40 h - cumR (M.V a) 40 l ≤ cv a)
    (hh : ∀ a : ℕ, a < 40 → ∃ l h : ℝ, l ≤ h ∧ (∀ x, (x, (a : ℝ) / 4) ∈ S → l ≤ x * 16777216 ∧ x * 16777216 ≤ h) ∧ cumR (M.H a) 40 h - cumR (M.H a) 40 l ≤ ch a)
    (ha : ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, (M.rho a b : ℝ) * (volume (S ∩ cellR a b)).toReal ≤ ca) :
    M.measure W S ≤ ENNReal.ofReal (((∑ a ∈ Finset.range 40, cv a) + (∑ a ∈ Finset.range 40, ch a) + 16777216 * ca) / (W * 16777216)) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have kv := fun a (ha : a < 40) => row_le (v := M.V a) (n := 40) hW hS (fun y => ((a : ℝ) / 4, y)) (cv a) (measV _) (hv a ha)
  have kh := fun a (ha : a < 40) => row_le (v := M.H a) (n := 40) hW hS (fun x => (x, (a : ℝ) / 4)) (ch a) (measH _) (hh a ha)
  have a0 : 0 ≤ ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, (M.rho a b : ℝ) * (volume (S ∩ cellR a b)).toReal :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have v0 : 0 ≤ ∑ a ∈ Finset.range 40, cv a := Finset.sum_nonneg fun a h => (kv a (Finset.mem_range.1 h)).1
  have h0 : 0 ≤ ∑ a ∈ Finset.range 40, ch a := Finset.sum_nonneg fun a h => (kh a (Finset.mem_range.1 h)).1
  rw [GM.measure_apply]
  simp only [Finset.sum_add_distrib]
  rw [add_div, add_div, ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith [a0.trans ha]) (by positivity)), ENNReal.ofReal_add (by positivity) (by positivity)]
  have A : ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, ((M.rho a b : ENNReal) / W) * volume.restrict (cellR a b) S ≤ ENNReal.ofReal (16777216 * ca / (W * 16777216)) := by
    calc _ = ENNReal.ofReal ((∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, (M.rho a b : ℝ) * (volume (S ∩ cellR a b)).toReal) / W) := by
          rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hW'.le]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun b _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hW'.le]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Measure.restrict_apply hS, mul_div_right_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hW', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            ENNReal.ofReal_toReal (ne_top_of_le_ne_top fS (measure_mono inter_subset_left))]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [mul_comm (16777216 : ℝ) ca, mul_div_mul_right _ _ (by norm_num : (16777216 : ℝ) ≠ 0)]
          exact div_le_div_of_nonneg_right ha hW'.le)
  have Vv : ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, ((M.V a b : ENNReal) / W) * segV a b S ≤ ENNReal.ofReal ((∑ a ∈ Finset.range 40, cv a) / (W * 16777216)) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun a h => div_nonneg (kv a (Finset.mem_range.1 h)).1 (by positivity)]
    exact Finset.sum_le_sum fun a h => (kv a (Finset.mem_range.1 h)).2
  have Hh : ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, ((M.H a b : ENNReal) / W) * segH a b S ≤ ENNReal.ofReal ((∑ a ∈ Finset.range 40, ch a) / (W * 16777216)) := by
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun a h => div_nonneg (kh a (Finset.mem_range.1 h)).1 (by positivity)]
    exact Finset.sum_le_sum fun a h => (kh a (Finset.mem_range.1 h)).2
  calc _ ≤ ENNReal.ofReal (16777216 * ca / (W * 16777216)) + ENNReal.ofReal ((∑ a ∈ Finset.range 40, cv a) / (W * 16777216)) +
        ENNReal.ofReal ((∑ a ∈ Finset.range 40, ch a) / (W * 16777216)) := add_le_add (add_le_add A Vv) Hh
    _ = _ := by ring

/-! ### The tables -/

/-- Digit of the entry `(a, b)` in block `r`. -/
def idx (r a b : ℕ) : ℕ := (r * 36 + a) * 40 + b

/-- The packed tables belong to four grid models.  `l r gx gy` is the reference density `λ` of a translate, `lim = ⌊ε W 2^24⌋`. -/
structure PackAff (T : Aff.Tab) (M : ℕ → GM) (W lim : ℕ) (l : ℕ → ℕ → ℕ → ℕ) : Prop where
  wv : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.WV (idx r a b) = (M r).V (a + 1) b
  cv : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.CV (idx r a b) = 4194304 * ∑ j ∈ Finset.range b, (M r).V (a + 1) j
  wh : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.WH (idx r a b) = (M r).H (b + 1) a
  ch : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.CH (idx r a b) = 4194304 * ∑ j ∈ Finset.range a, (M r).H (b + 1) j
  guard : ∀ i, dig T.G i = if i < 5760 then 2 ^ 47 else 0
  limit : ∀ r < 4, ∀ gx < 26, ∀ gy < 26, l r gx gy ≤ W ∧ dig T.L (idx r gx gy) = 2 ^ 47 + (lim + (W - l r gx gy) * 16777216)
  limit' : ∀ i, ∃ e ≤ 2 ^ 46, dig T.L i = if i < 5760 then 2 ^ 47 + e else 0
  tv : Tabs T.CV T.WV
  th : Tabs T.CH T.WH
  cells : CellsOK T.cells
  cell : ∀ r < 4, ∀ gx < 26, ∀ gy < 26, ∀ j < 7, ∀ i < 7,
    dig ((T.cells.getD j []).getD i (0, 0)).1 (idx r gx gy) = (M r).rho (gx + 1 + i) (gy + 1 + j) - l r gx gy ∧
    dig ((T.cells.getD j []).getD i (0, 0)).2 (idx r gx gy) = l r gx gy - (M r).rho (gx + 1 + i) (gy + 1 + j)

theorem cumR_at (v : ℕ → ℕ) {n j : ℕ} (hj : j < n) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 4194304) :
    cumR v n (j * 4194304 + ρ) = 4194304 * ∑ b ∈ Finset.range j, (v b : ℝ) + ρ * v j := by
  have c1 : ∀ b, b < j → clamp (j * 4194304 + ρ) b = 4194304 := by
    intro b hb
    have : (b : ℝ) + 1 ≤ j := by exact_mod_cast hb
    rw [clamp, max_eq_right (by nlinarith), min_eq_left (by nlinarith)]
  have c2 : clamp (j * 4194304 + ρ) j = ρ := by
    rw [clamp, max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  have c3 : ∀ b, j < b → clamp (j * 4194304 + ρ) b = 0 := by
    intro b hb
    have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hb
    rw [clamp, max_eq_left (by nlinarith), min_eq_right (by norm_num)]
  have e2 : ∑ b ∈ Finset.range (j + 1), (v b : ℝ) * clamp (j * 4194304 + ρ) b = cumR v n (j * 4194304 + ρ) := by
    refine Finset.sum_subset (Finset.range_mono hj) fun b _ hb => ?_
    rw [c3 b (by simpa using hb), mul_zero]
  rw [← e2, Finset.sum_range_succ, c2, Finset.sum_congr rfl fun b hb => by rw [c1 b (Finset.mem_range.1 hb)], ← Finset.sum_mul]; ring

theorem link_v {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} (hT : PackAff T M W lim l) {r gx gy i : ℕ} (hr : r < 4) (hx : gx < 26)
    (hy : gy < 26) (hi : i < 8) : Link T.CV T.WV 40 1 i (idx r gx gy) fun z => cumR ((M r).V (gx + 1 + i)) 40 (((gy : ℝ) + 4) * 4194304 + z) := by
  intro j hj z h1 h2
  have e : idx r gx gy + (i * 40 + j * 1) = idx r (gx + i) (gy + j) := by unfold idx; ring
  rw [e, hT.cv r hr _ (by omega) _ (by omega), hT.wv r hr _ (by omega) _ (by omega), show gx + i + 1 = gx + 1 + i by ring]
  have := cumR_at ((M r).V (gx + 1 + i)) (n := 40) (j := gy + j) (by omega) (ρ := z + 16777216 - 4194304 * j) (by linarith) (by linarith)
  push_cast at this ⊢
  rw [show ((gy : ℝ) + 4) * 4194304 + z = (gy + j) * 4194304 + (z + 16777216 - 4194304 * j) by ring, this]; ring

theorem link_h {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} (hT : PackAff T M W lim l) {r gx gy i : ℕ} (hr : r < 4) (hx : gx < 26)
    (hy : gy < 26) (hi : i < 8) : Link T.CH T.WH 1 40 i (idx r gx gy) fun z => cumR ((M r).H (gy + 1 + i)) 40 (((gx : ℝ) + 4) * 4194304 + z) := by
  intro j hj z h1 h2
  have e : idx r gx gy + (i * 1 + j * 40) = idx r (gx + j) (gy + i) := by unfold idx; ring
  rw [e, hT.ch r hr _ (by omega) _ (by omega), hT.wh r hr _ (by omega) _ (by omega), show gy + i + 1 = gy + 1 + i by ring]
  have := cumR_at ((M r).H (gy + 1 + i)) (n := 40) (j := gx + j) (by omega) (ρ := z + 16777216 - 4194304 * j) (by linarith) (by linarith)
  push_cast at this ⊢
  rw [show ((gx : ℝ) + 4) * 4194304 + z = (gx + j) * 4194304 + (z + 16777216 - 4194304 * j) by ring, this]; ring

/-! ### The last comparison -/

theorem lemma4d {L G P N n : ℕ} {lim : ℕ → ℕ} (hG : ∀ i, dig G i = if i < n then 2 ^ 47 else 0)
    (hL : ∀ i, dig L i = if i < n then 2 ^ 47 + lim i else 0) (hlim : ∀ i, lim i ≤ 2 ^ 46)
    (hP : ∀ i, dig P i ≤ 2 ^ 47) (hN : ∀ i, dig N i < 2 ^ 46) (hP0 : ∀ i, n ≤ i → dig P i = 0)
    (e0 : Nat.beq (Nat.land (L + N - P) G) G = true) : ∀ i < n, dig P i ≤ lim i + dig N i := by
  have hLN : ∀ i, dig (L + N) i = dig L i + dig N i := fun i => dig_add (fun i => by
      have h1 := hL i; have h2 := hN i; have h3 := hlim i
      split_ifs at h1 <;> omega) i
  have hle : ∀ i, dig P i ≤ dig (L + N) i := by
    intro i
    rw [hLN, hL]
    have := hP i
    split_ifs with c
    · omega
    · rw [hP0 i (not_lt.1 c)]; exact Nat.zero_le _
  have hA : ∀ i, dig (L + N - P) i = dig L i + dig N i - dig P i := fun i => by rw [dig_sub hle, hLN]
  intro i hi
  have e : Nat.land (L + N - P) G = G := Nat.eq_of_beq_eq_true e0
  have h1 : dig (L + N - P) i &&& 2 ^ 47 = 2 ^ 47 := by
    have := congrArg (fun X => dig X i) e
    rw [show Nat.land (L + N - P) G = (L + N - P) &&& G from rfl] at this
    rwa [dig_land, hG, ite_eq_left hi] at this
  have h2 : dig (L + N - P) i < 2 ^ 48 := Nat.mod_lt _ (by norm_num)
  have h3 := (land_guard h2).1 h1
  rw [hA, hL, ite_eq_left hi] at h3
  have := hP i
  omega

theorem final_sound {T : Aff.Tab} {A : Acc} (h : Aff.final T A = true) (hG : ∀ i, dig T.G i = if i < 5760 then 2 ^ 47 else 0)
    (hL : ∀ i, ∃ e ≤ 2 ^ 46, dig T.L i = if i < 5760 then 2 ^ 47 + e else 0) (hA : A.Bd (2 ^ 45 + 2 ^ 43) (2 ^ 42)) {m : ℕ} (hm : m < 5760)
    {ξ η τ : ℝ} (hq : Cube ξ η τ) : A.val m ξ η τ ≤ (dig T.L m : ℝ) - 2 ^ 47 := by
  choose e he hL using hL
  have key : ∀ x x' y y' z z', BP x x' (2 ^ 42) → BP y y' (2 ^ 42) → BP z z' (2 ^ 42) →
      Nat.beq (Nat.land (T.L + A.n0 + x' + y' + z' - (A.p0 + x + y + z)) T.G) T.G = true →
      (dig A.p0 m : ℝ) + dig x m + dig y m + dig z m ≤ e m + dig A.n0 m + dig x' m + dig y' m + dig z' m := by
    intro x x' y y' z z' hx hy hz h
    have s3 : ∀ a b c d : ℕ, (∀ i, dig a i ≤ 2 ^ 45 + 2 ^ 43) → (∀ i, dig b i ≤ 2 ^ 42) → (∀ i, dig c i ≤ 2 ^ 42) → (∀ i, dig d i ≤ 2 ^ 42) →
        ∀ i, dig (a + b + c + d) i = dig a i + dig b i + dig c i + dig d i := by
      intro a b c d ha hb hc hd i
      have e1 : ∀ i, dig (a + b) i = dig a i + dig b i := dig_add fun i => by have := ha i; have := hb i; omega
      have e2 : ∀ i, dig (a + b + c) i = dig a i + dig b i + dig c i := fun i => by
        rw [dig_add (fun i => by rw [e1]; have := ha i; have := hb i; have := hc i; omega), e1]
      rw [dig_add (fun i => by rw [e2]; have := ha i; have := hb i; have := hc i; have := hd i; omega), e2]
    have P := s3 A.p0 x y z (fun i => (hA.o i).1) (fun i => (hx i).1) (fun i => (hy i).1) (fun i => (hz i).1)
    have N := s3 A.n0 x' y' z' (fun i => (hA.o i).2.1) (fun i => (hx i).2.1) (fun i => (hy i).2.1) (fun i => (hz i).2.1)
    have h' : Nat.beq (Nat.land (T.L + (A.n0 + x' + y' + z') - (A.p0 + x + y + z)) T.G) T.G = true := by
      rw [← h]; congr 3; ring
    have r := lemma4d hG hL he (fun i => by rw [P]; have := (hA.o i).1; have := (hx i).1; have := (hy i).1; have := (hz i).1; omega)
      (fun i => by rw [N]; have := (hA.o i).2.1; have := (hx i).2.1; have := (hy i).2.1; have := (hz i).2.1; omega)
      (fun i hi => by rw [P, ((hA.o i).2.2 hi).1, ((hx i).2.2 hi).1, ((hy i).2.2 hi).1, ((hz i).2.2 hi).1]) h' m hm
    rw [P, N] at r
    have r' : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 r
    push_cast at r'; linarith
  unfold Aff.final at h
  simp only [aforce_eq, Bool.and_eq_true] at h
  have X := hA.x
  have Y := hA.y
  have Z := hA.t
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := h
  have k1 := key _ _ _ _ _ _ X Y Z h1
  have k2 := key _ _ _ _ _ _ X Y Z.symm h2
  have k3 := key _ _ _ _ _ _ X Y.symm Z h3
  have k4 := key _ _ _ _ _ _ X Y.symm Z.symm h4
  have k5 := key _ _ _ _ _ _ X.symm Y Z h5
  have k6 := key _ _ _ _ _ _ X.symm Y Z.symm h6
  have k7 := key _ _ _ _ _ _ X.symm Y.symm Z h7
  have k8 := key _ _ _ _ _ _ X.symm Y.symm Z.symm h8
  have eL : (dig T.L m : ℝ) - 2 ^ 47 = e m := by rw [hL, ite_eq_left hm]; push_cast; ring
  rw [eL]
  have ab : ∀ (d t : ℝ), |t| ≤ 1 → d * t ≤ |d| := fun d t ht => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht
  have a1 := ab ((dig A.px m : ℝ) - dig A.nx m) ξ hq.1
  have a2 := ab ((dig A.py m : ℝ) - dig A.ny m) η hq.2.1
  have a3 := ab ((dig A.pt m : ℝ) - dig A.nt m) τ hq.2.2
  unfold Acc.val
  rcases abs_cases ((dig A.px m : ℝ) - dig A.nx m) with ⟨u1, _⟩ | ⟨u1, _⟩ <;> rcases abs_cases ((dig A.py m : ℝ) - dig A.ny m) with ⟨u2, _⟩ | ⟨u2, _⟩ <;>
    rcases abs_cases ((dig A.pt m : ℝ) - dig A.nt m) with ⟨u3, _⟩ | ⟨u3, _⟩ <;> rw [u1] at a1 <;> rw [u2] at a2 <;> rw [u3] at a3 <;> linarith

end SquareCover.Sound

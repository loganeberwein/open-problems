import SquareCover.Sound.AffTables

/-! The measure for `k ≥ 10` (Section F of the notes): the corner model, the side model and the measure of the box.
The numbers are written by `gen/aff/mkmodel.py`; `W = 10000`. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

def clT : ℕ := 0x27101e31271027101e3e11960bc80d36121d08780000000000360000000000001e311eac2c8d2b281c621fc51fc2260f0efc276315391ccf0525025f1bc2000027102c8d26271c591a51242925f81da716362d290b771ed5000000002eeb2e5e27102b281c59212729c114b102a100000fc1055f0000000001a5000000000a581e3e1c621a5129c10b381bfb06fd173c10c813b8000000000371011a0000000011961fc5242914b11bfb2dfe265e17230ce139121e4105e60000058d129400000bc81fc225f802a106fd265e2c8a000015a22042171800000000000015c500000d36260f1da70000173c17230000000000000dc0000000000000000000000000121d0efc16360fc110c80ce115a2000000000bb2000000000000041500000000087827632d29055f13b8391220420dc00bb21824152612760000000018d30000000015390b77000000001e4117180000000015261d7b0000000000000859000000001ccf1ed50000000005e6000000000000127600000000000000000000000000360525000001a50371000000000000000000000000000000000000000000000000025f00000000011a058d000000000415000000000000000000000000000000001bc22eeb00000000129415c50000000018d30859000000000000000008aa000000002e5e0a58000000000000000000000000000000000000000008aa0000
def hsT : ℕ := 0x145000000000000000000000000000000080000000000000000005100000000000000000000000000000000000000000000000000000000056c00000000000000000000000000000007000000000000005d00000000000000000000000000f200a50188000002cb07a50ad90ae3056309290a9d14f70a270d360f7c1047000001a001ca00000000000000000000000000000000000800520000000000000000030a01e30000000000000000000000000000000000000000056d000000000162012e02840000005f000000000000000000ec0000000000000000049501c500f904800418018a02d608f80c7c0ace05a3091b0ab614da0a1a0d470f70104f0000040800000080000000000000021a008200000000014a00db0000000000000000000001bc00000000000001c100000000015601a20000000000000000004a00000209000000580000028400000000000002230000000000000000088106bc099106a3094a0a1d071609c410e20a870b03091f0abc14d00a0d0d980f1d1096000201570159004d00c20089000000000079000000000000000000000000000000000067000000000000004d00000000000000fd00000000000000000000033102b800000061000000000000055301bb00000203000003170000000004bc00000d3e123909290d0a0e2115ea11170e9c0dfe13940dd615360c3c11cf0cee190d
def laT : ℕ := 0x7f00a9e0ae3055509390a9e14f80a280d2f0f841047
def alT : ℕ := 0x212610e1101a101a101a101a021002100210021002100210
def bnT : ℕ := 0x72a0000000000000e48
def bfT : ℕ := 0x2f306920644068104fd069407240b05021806d706ed104b

/-- 16-bit digit. -/
def tb (X i : ℕ) : ℕ := Nat.mod (Nat.shiftRight X (16 * i)) 65536

/-- Area density by height. -/
def sr (j : ℕ) : ℕ := cond (Nat.ble 12 j) 10000 (tb alT j)
/-- Density on row `j` (parallel to the side) at a position `m` mod 4. -/
def sh (j m : ℕ) : ℕ := cond (Nat.ble 12 j) 0 (cond (Nat.beq m 0 || Nat.beq m 3) (tb bnT j) (tb bfT j))
/-- Density on the integer lines orthogonal to the side, by height. -/
def sv (j : ℕ) : ℕ := cond (Nat.ble 12 j) 0 (tb laT j)

/-- Corner: cells, and line `j`, piece `i`. -/
def cr (i j : ℕ) : ℕ := cond (Nat.ble 16 i) (sr j) (cond (Nat.ble 16 j) (sr i) (tb clT (16 * i + j)))
def cl (j i : ℕ) : ℕ := cond (Nat.ble 16 i) (sh j (i % 4)) (cond (Nat.ble 16 j) (cond (Nat.beq (j % 4) 0) (sv i) 0) (tb hsT (16 * j + i)))

/-- The quadrant model of a corner. -/
def cornerM : PM := ⟨fun a b => if 0 ≤ a ∧ 0 ≤ b then cr a.toNat b.toNat else 0, fun a b => if 0 ≤ a ∧ 0 ≤ b then cl a.toNat b.toNat else 0,
  fun a b => if 0 ≤ a ∧ 0 ≤ b then cl a.toNat b.toNat else 0⟩

/-- The half-plane model of a side. -/
def sideM : PM := ⟨fun _ b => if 0 ≤ b then sr b.toNat else 0, fun a b => if a % 4 = 0 ∧ 0 ≤ b then sv b.toNat else 0,
  fun a b => if 0 ≤ a then sh a.toNat (b % 4).toNat else 0⟩

def cornerN : NM := ⟨fun p q => cond (Nat.ble 40 p && Nat.ble 40 q) (cr (p - 40) (q - 40)) 0, fun p q => cond (Nat.ble 40 p && Nat.ble 40 q) (cl (p - 40) (q - 40)) 0,
  fun p q => cond (Nat.ble 40 p && Nat.ble 40 q) (cl (p - 40) (q - 40)) 0⟩
def sideN : NM := ⟨fun _ q => cond (Nat.ble 40 q) (sr (q - 40)) 0, fun p q => cond (Nat.beq (p % 4) 0 && Nat.ble 40 q) (sv (q - 40)) 0,
  fun p q => cond (Nat.ble 40 p) (sh (p - 40) (q % 4)) 0⟩

theorem cornerN_rep : cornerN.Rep cornerM := by
  have key : ∀ (f : ℕ → ℕ → ℕ) (p q : ℕ), (if 0 ≤ (p : ℤ) - 40 ∧ 0 ≤ (q : ℤ) - 40 then f ((p : ℤ) - 40).toNat ((q : ℤ) - 40).toNat else 0) =
      cond (Nat.ble 40 p && Nat.ble 40 q) (f (p - 40) (q - 40)) 0 := fun f p q => by
    rw [cond_and, show ((p : ℤ) - 40).toNat = p - 40 by omega, show ((q : ℤ) - 40).toNat = q - 40 by omega]
    split_ifs <;> first | rfl | omega
  exact ⟨key cr, key cl, key cl⟩

theorem sideN_rep : sideN.Rep sideM := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩
  · simp only [sideM, sideN]
    rw [cond_ble, show ((q : ℤ) - 40).toNat = q - 40 by omega]
    split_ifs <;> first | rfl | omega
  · simp only [sideM, sideN]
    rw [show ((q : ℤ) - 40).toNat = q - 40 by omega]
    rcases Nat.eq_zero_or_pos (p % 4) with h | h
    · rw [h, show Nat.beq 0 0 = true from rfl, Bool.true_and, cond_ble]
      split_ifs <;> first | rfl | omega
    · rw [show Nat.beq (p % 4) 0 = false from Bool.eq_false_iff.2 fun g => by have := Nat.eq_of_beq_eq_true g; omega, Bool.false_and, Bool.cond_false,
        ite_eq_right (by omega)]
  · simp only [sideM, sideN]
    rw [cond_ble, show ((p : ℤ) - 40).toNat = p - 40 by omega, show (((q : ℤ) - 40) % 4).toNat = q % 4 by omega]
    split_ifs <;> first | rfl | omega

theorem cr_far {i i' j : ℕ} (h : i = i' ∨ 16 ≤ i ∧ 16 ≤ i') : cr i j = cr i' j := by
  rcases h with rfl | ⟨h1, h2⟩
  · rfl
  · unfold cr; rw [cond_ble_pos h1, cond_ble_pos h2]

theorem cr_symm (i j : ℕ) : cr i j = cr j i := by
  unfold cr
  simp only [cond_ble]
  have k : ∀ i < 16, ∀ j < 16, tb clT (16 * i + j) = tb clT (16 * j + i) := by decide +kernel
  split_ifs with h1 h2 h2
  · unfold sr; rw [cond_ble_pos (by omega), cond_ble_pos (by omega)]
  · rfl
  · rfl
  · exact k i (by omega) j (by omega)

theorem cr_far' {i j j' : ℕ} (h : j = j' ∨ 16 ≤ j ∧ 16 ≤ j') : cr i j = cr i j' := by rw [cr_symm, cr_far h, cr_symm]

/-- Position classes along a side. -/
def cls (i : ℕ) : Prop := i % 4 = 0 ∨ i % 4 = 3

theorem sh_cls {j m m' : ℕ} (h : (m = 0 ∨ m = 3) ↔ (m' = 0 ∨ m' = 3)) : sh j m = sh j m' := by
  have e : ∀ m, (Nat.beq m 0 || Nat.beq m 3) = decide (m = 0 ∨ m = 3) := fun m => by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq]
    exact or_congr ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩ ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩
  unfold sh; rw [e, e, decide_eq_decide.2 h]

theorem beq0 (a : ℕ) {α : Type} (x y : α) : cond (Nat.beq (a % 4) 0) x y = if a % 4 = 0 then x else y := by
  by_cases h : a % 4 = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.2 fun g => h (Nat.eq_of_beq_eq_true g)]; rfl

theorem cl_eq (j i : ℕ) : cl j i = if 16 ≤ i then sh j (i % 4) else if 16 ≤ j then (if j % 4 = 0 then sv i else 0) else tb hsT (16 * j + i) := by
  unfold cl; rw [cond_ble, cond_ble, beq0]

theorem cl_far {i i' j j' : ℕ} (hi : i = i' ∨ 16 ≤ i ∧ 16 ≤ i' ∧ (cls i ↔ cls i')) (hj : j = j' ∨ 16 ≤ j ∧ 16 ≤ j' ∧ (j % 4 = 0 ↔ j' % 4 = 0)) :
    cl j i = cl j' i' := by
  have s0 : ∀ j m, 16 ≤ j → sh j m = 0 := fun j m h => by unfold sh; rw [cond_ble_pos (by omega)]
  rw [cl_eq, cl_eq]
  rcases hi with rfl | ⟨h1, h2, h3⟩
  · rcases hj with rfl | ⟨g1, g2, g3⟩
    · rfl
    · split_ifs with a b c <;> first | rfl | omega | rw [s0 _ _ g1, s0 _ _ g2]
  · rw [ite_eq_left h1, ite_eq_left h2]
    rcases hj with rfl | ⟨g1, g2, g3⟩
    · exact sh_cls h3
    · rw [s0 _ _ g1, s0 _ _ g2]

theorem cornerM_swap : cornerM.swap = cornerM := by
  ext a b
  · show (if 0 ≤ b ∧ 0 ≤ a then cr b.toNat a.toNat else 0) = if 0 ≤ a ∧ 0 ≤ b then cr a.toNat b.toNat else 0
    rw [cr_symm]; simp only [and_comm]
  · rfl
  · rfl

theorem sideM_flip : sideM.flip 0 = sideM := by
  ext a b
  · rfl
  · show (if (0 - a) % 4 = 0 ∧ 0 ≤ b then sv b.toNat else 0) = if a % 4 = 0 ∧ 0 ≤ b then sv b.toNat else 0
    split_ifs <;> first | rfl | omega
  · show (if 0 ≤ a then sh a.toNat ((0 - 1 - b) % 4).toNat else 0) = if 0 ≤ a then sh a.toNat (b % 4).toNat else 0
    rw [sh_cls (m := ((0 - 1 - b) % 4).toNat) (m' := (b % 4).toNat) (by omega)]

/-- Directions up to quarter turns. -/
theorem wlog_quarter {P : ℝ → ℝ → Prop} (hP : ∀ c s, P (-s) c ↔ P c s) (H : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → 0 ≤ s → 0 ≤ c → P c s) (c s : ℝ)
    (h : c ^ 2 + s ^ 2 = 1) : P c s := by
  have h2 : ∀ c s : ℝ, P (-c) (-s) ↔ P c s := fun c s => (hP (-s) c).trans (hP c s)
  rcases le_total 0 c with hc | hc <;> rcases le_total 0 s with hs | hs
  · exact H c s h hs hc
  · rw [← hP]; exact H (-s) c (by linarith [neg_sq s]) hc (by linarith)
  · have := (hP s (-c)).2 (H s (-c) (by linarith [neg_sq c]) (by linarith) hs)
    rwa [neg_neg] at this
  · rw [← h2]; exact H (-c) (-s) (by linarith [neg_sq s, neg_sq c]) (by linarith) (by linarith)

/-- **Corner.** -/
theorem corner_all {lim : ℕ} (R : ARoots cornerM.wins 10000 lim 0) {z : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hx : -(3 / 4) < z.1 ∧ z.1 < 23 / 4)
    (hy : -(3 / 4) < z.2 ∧ z.2 < 23 / 4) : cornerM.measure 10000 (openSq 1 z c s) ≤ ENNReal.ofReal (1 + lim / (10000 * 16777216)) := by
  have key : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ s → s ≤ c → (-(3 / 4) < z.1 ∧ z.1 < 23 / 4) → (-(3 / 4) < z.2 ∧ z.2 < 23 / 4) →
      cornerM.measure 10000 (openSq 1 z c s) ≤ ENNReal.ofReal (1 + lim / (10000 * 16777216)) := fun z c s h1 hs hc hx hy => by
    obtain ⟨τ, t0, t1, e1, e2⟩ := tilt_of h1 hs hc
    have := R.all (by norm_num) (by simpa using t0) t1 hx hy
    rw [e1, e2] at this
    exact_mod_cast this
  refine wlog_quarter (P := fun c s => cornerM.measure 10000 (openSq 1 z c s) ≤ ENNReal.ofReal (1 + lim / (10000 * 16777216)))
    (fun c s => by rw [sq_turn]) (fun c s h1 hs hc => ?_) c s h1
  rcases le_total s c with h | h
  · exact key z c s h1 hs h hx hy
  · rw [PM.swap_sq, cornerM_swap]; exact key _ s c (by linarith) hc h hy hx

/-- What Section T of the notes proves: tilts with `tan (θ/2) ≤ 1/64`. -/
def SideTiny : Prop := ∀ τ : ℝ, 0 ≤ τ → τ ≤ 16384 → ∀ z : ℝ × ℝ, sideM.measure 10000 (openSq 1 z (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20)))) ≤ 1

theorem sideM_shift (n : ℤ) (z : ℝ × ℝ) (c s : ℝ) : sideM.measure 10000 (openSq 1 z c s) = sideM.measure 10000 (openSq 1 (z.1 + n, z.2) c s) := by
  refine mass_congr (4 * n) 0 (measurable_openSq _ _ _) (measurable_openSq _ _ _) (fun x y => ?_) (fun a b _ _ _ _ _ => ?_) (fun a b _ _ _ => ?_) fun a b _ _ _ => ?_
  · have e1 : uc (z.1 + n, z.2) c s (x + ((4 * n : ℤ) : ℝ) / 4, y + ((0 : ℤ) : ℝ) / 4) = uc z c s (x, y) := by unfold uc; push_cast; ring
    have e2 : vc (z.1 + n, z.2) c s (x + ((4 * n : ℤ) : ℝ) / 4, y + ((0 : ℤ) : ℝ) / 4) = vc z c s (x, y) := by unfold vc; push_cast; ring
    simp only [openSq, mem_ofPred_eq, e1, e2]
  · simp only [sideM, add_zero]
  · simp only [sideM, add_zero, show (a + 4 * n) % 4 = a % 4 by omega]
  · simp only [sideM, add_zero, show (b + 4 * n) % 4 = b % 4 by omega]

/-- **Side.** -/
theorem side_all (R : ARoots sideM.wins 10000 0 2) (T : SideTiny) {z : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1)
    (hy : -(3 / 4) < z.2 ∧ z.2 < 23 / 4) : sideM.measure 10000 (openSq 1 z c s) ≤ 1 := by
  have key : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ s → s ≤ c → (-(3 / 4) < z.2 ∧ z.2 < 23 / 4) →
      sideM.measure 10000 (openSq 1 z c s) ≤ 1 := fun z c s h1 hs hc hy => by
    obtain ⟨τ, t0, t1, e1, e2⟩ := tilt_of h1 hs hc
    rcases le_total τ 16384 with h | h
    · have := T τ t0 h z; rwa [e1, e2] at this
    · rw [sideM_shift (-⌊z.1⌋)]
      have f1 := Int.floor_le z.1
      have f2 := Int.lt_floor_add_one z.1
      have := R.all (z := (z.1 + ((-⌊z.1⌋ : ℤ) : ℝ), z.2)) (by norm_num) (by push_cast; linarith) t1 (by push_cast; constructor <;> linarith) hy
      rw [e1, e2] at this
      simpa using this
  refine wlog_quarter (P := fun c s => sideM.measure 10000 (openSq 1 z c s) ≤ 1) (fun c s => by rw [sq_turn]) (fun c s h1 hs hc => ?_) c s h1
  rcases le_total s c with h | h
  · exact key z c s h1 hs h hy
  · rw [PM.flip_sq _ 0, sideM_flip, sq_turn]; exact key _ s c (by linarith) hc h hy

end SquareCover.Sound

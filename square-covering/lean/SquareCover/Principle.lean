/-
  The weight principle: a measure on `[0,k]²` giving every open unit square mass at most 1
  and of total mass more than `N` shows that `N` closed unit squares cannot cover a square of
  side greater than `k`.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace SquareCover

open MeasureTheory

/-- First coordinate of `p` in the frame centred at `z` with first axis `(c, s)`. -/
def uc (z : ℝ × ℝ) (c s : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 - z.1) * c + (p.2 - z.2) * s

/-- Second coordinate of `p` in that frame (second axis `(-s, c)`). -/
def vc (z : ℝ × ℝ) (c s : ℝ) (p : ℝ × ℝ) : ℝ := -(p.1 - z.1) * s + (p.2 - z.2) * c

/-- The open square of side `a`, centre `z`, axes `(c, s)`, `(-s, c)` (with `c² + s² = 1`). -/
def openSq (a : ℝ) (z : ℝ × ℝ) (c s : ℝ) : Set (ℝ × ℝ) :=
  {p | |uc z c s p| < a / 2 ∧ |vc z c s p| < a / 2}

/-- The closed square of side `a`, centre `z`, axes `(c, s)`, `(-s, c)`. -/
def closedSq (a : ℝ) (z : ℝ × ℝ) (c s : ℝ) : Set (ℝ × ℝ) :=
  {p | |uc z c s p| ≤ a / 2 ∧ |vc z c s p| ≤ a / 2}

/-- The axis-parallel target square `[0, L]²`. -/
def box (L : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 L

/-- A placement of a square: centre and unit direction of one side. -/
structure Placement where
  z : ℝ × ℝ
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1

/-- `N` closed unit squares cover the set `A`. -/
def Covers (N : ℕ) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ P : Fin N → Placement, A ⊆ ⋃ i, closedSq 1 (P i).z (P i).c (P i).s

/-- **Weight principle** (with the scaling step). If `μ` gives every open unit square mass at
most `1` and `[0,k]²` mass more than `N`, then `N` closed unit squares cannot cover `[0,L]²`
for any `L > k`. -/
theorem weight_principle (μ : Measure (ℝ × ℝ)) (k L : ℝ) (N : ℕ) (hk : 0 < k) (hkL : k < L)
    (hμ : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1)
    (htot : (N : ENNReal) < μ (box k)) : ¬ Covers N (box L) := by
  rintro ⟨P, hP⟩
  have hL : 0 < L := hk.trans hkL
  set r : ℝ := k / L with hr
  have hr0 : 0 < r := div_pos hk hL
  have hr1 : r < 1 := (div_lt_one hL).2 hkL
  have hsub : box k ⊆ ⋃ i, openSq 1 (r * (P i).z.1, r * (P i).z.2) (P i).c (P i).s := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
    have hq : (p.1 / r, p.2 / r) ∈ box L := by
      have hkr : k / r = L := by rw [hr]; field_simp
      refine ⟨⟨div_nonneg h1 hr0.le, ?_⟩, ⟨div_nonneg h3 hr0.le, ?_⟩⟩
      · exact (div_le_div_of_nonneg_right h2 hr0.le).trans hkr.le
      · exact (div_le_div_of_nonneg_right h4 hr0.le).trans hkr.le
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hP hq)
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have hu : uc (r * (P i).z.1, r * (P i).z.2) (P i).c (P i).s p
        = r * uc (P i).z (P i).c (P i).s (p.1 / r, p.2 / r) := by
      unfold uc; field_simp
    have hv : vc (r * (P i).z.1, r * (P i).z.2) (P i).c (P i).s p
        = r * vc (P i).z (P i).c (P i).s (p.1 / r, p.2 / r) := by
      unfold vc; field_simp
    obtain ⟨a, b⟩ := hi
    constructor
    · rw [hu, abs_mul, abs_of_pos hr0]
      calc r * _ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left a hr0.le
        _ < 1 / 2 := by linarith
    · rw [hv, abs_mul, abs_of_pos hr0]
      calc r * _ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left b hr0.le
        _ < 1 / 2 := by linarith
  have h1 : μ (box k) ≤ N := by
    calc μ (box k) ≤ μ (⋃ i, openSq 1 (r * (P i).z.1, r * (P i).z.2) (P i).c (P i).s) :=
          measure_mono hsub
      _ ≤ ∑ i, μ (openSq 1 (r * (P i).z.1, r * (P i).z.2) (P i).c (P i).s) :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : Fin N, (1 : ENNReal) :=
          Finset.sum_le_sum fun i _ => hμ _ _ _ (P i).unit
      _ = N := by simp
  exact absurd (h1.trans_lt htot) (lt_irrefl _)

/-- The same for a target square in an arbitrary position: move it to `[0,L]²`. -/
theorem covers_box_of_covers_closedSq (N : ℕ) (L : ℝ) (w : Placement)
    (h : Covers N (closedSq L w.z w.c w.s)) : Covers N (box L) := by
  obtain ⟨P, hP⟩ := h
  have hw := w.unit
  refine ⟨fun i => ⟨(uc w.z w.c w.s (P i).z + L / 2, vc w.z w.c w.s (P i).z + L / 2),
    (P i).c * w.c + (P i).s * w.s, (P i).s * w.c - (P i).c * w.s, ?_⟩, ?_⟩
  · linear_combination (w.c ^ 2 + w.s ^ 2) * (P i).unit + hw
  intro p hp
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  -- the point of the tilted square with local coordinates `p - (L/2, L/2)`
  set q : ℝ × ℝ := (w.z.1 + (p.1 - L / 2) * w.c - (p.2 - L / 2) * w.s,
    w.z.2 + (p.1 - L / 2) * w.s + (p.2 - L / 2) * w.c) with hq
  have hqu : uc w.z w.c w.s q = p.1 - L / 2 := by
    simp only [uc, hq]; linear_combination (p.1 - L / 2) * hw
  have hqv : vc w.z w.c w.s q = p.2 - L / 2 := by
    simp only [vc, hq]; linear_combination (p.2 - L / 2) * hw
  have hmem : q ∈ closedSq L w.z w.c w.s := by
    constructor
    · rw [hqu, abs_le]; constructor <;> linarith
    · rw [hqv, abs_le]; constructor <;> linarith
  obtain ⟨i, a, b⟩ := Set.mem_iUnion.1 (hP hmem)
  refine Set.mem_iUnion.2 ⟨i, ?_, ?_⟩
  · have e : uc (uc w.z w.c w.s (P i).z + L / 2, vc w.z w.c w.s (P i).z + L / 2)
        ((P i).c * w.c + (P i).s * w.s) ((P i).s * w.c - (P i).c * w.s) p
        = uc (P i).z (P i).c (P i).s q := by
      simp only [uc, vc, hq]
      linear_combination (((P i).z.1 - w.z.1) * (P i).c + ((P i).z.2 - w.z.2) * (P i).s) * (-hw)
    simpa only [e] using a
  · have e : vc (uc w.z w.c w.s (P i).z + L / 2, vc w.z w.c w.s (P i).z + L / 2)
        ((P i).c * w.c + (P i).s * w.s) ((P i).s * w.c - (P i).c * w.s) p
        = vc (P i).z (P i).c (P i).s q := by
      simp only [uc, vc, hq]
      linear_combination (-((P i).z.1 - w.z.1) * (P i).s + ((P i).z.2 - w.z.2) * (P i).c) * (-hw)
    simpa only [e] using b

/-- `k²` closed unit squares cover `[0,k]²`, so the bound `k` is attained. -/
theorem covers_grid (k : ℕ) (hk : 0 < k) : Covers (k * k) (box k) := by
  refine ⟨fun i => ⟨((i.val / k : ℕ) + 1 / 2, (i.val % k : ℕ) + 1 / 2), 1, 0, by norm_num⟩, ?_⟩
  intro p hp
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  have cell : ∀ x : ℝ, 0 ≤ x → x ≤ k → ∃ n < k, (n : ℝ) ≤ x ∧ x ≤ n + 1 := by
    intro x hx0 hxk
    by_cases h : ⌊x⌋₊ < k
    · exact ⟨_, h, Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
    · refine ⟨k - 1, by omega, ?_, ?_⟩
      · have : (k : ℝ) ≤ x := le_trans (by exact_mod_cast not_lt.1 h) (Nat.floor_le hx0)
        have : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
        linarith
      · have : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
        linarith
  obtain ⟨a, ha, a1, a2⟩ := cell p.1 h1 h2
  obtain ⟨b, hb, b1, b2⟩ := cell p.2 h3 h4
  have hlt : b + k * a < k * k := by
    calc b + k * a < k + k * a := by omega
      _ = k * (a + 1) := by ring
      _ ≤ k * k := Nat.mul_le_mul_left _ ha
  refine Set.mem_iUnion.2 ⟨⟨b + k * a, hlt⟩, ?_⟩
  have hd : (b + k * a) / k = a := by
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hb, zero_add]
  have hm : (b + k * a) % k = b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  constructor
  · simp only [uc, hd, hm, mul_one, mul_zero, add_zero, abs_le]
    constructor <;> linarith
  · simp only [vc, hd, hm, mul_one, mul_zero, neg_zero, zero_add, abs_le]
    constructor <;> linarith

end SquareCover

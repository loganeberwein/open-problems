/-
  What a measure must have in order to beat `k²`.

  Let `μ` give every open unit square mass at most `1`.
  * `side_mass`: `μ [0,k]² ≤ k² + μ (left side ∪ bottom side)`, and the same for any two
    adjacent sides (`adjacent_sides`).
  * `corner_measures_stop`: if the corners carry no mass and the sides carry none at distance
    `≥ 1` from the corners, then `μ [0,k]² ≤ k² + 2`.
-/
import SquareCover.Principle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace SquareCover.SideMass

open MeasureTheory Set

/-- `(a, a+1]` or `[a, a+1)`. -/
def half (σ : Bool) (a : ℝ) : Set ℝ := bif σ then Ioc a (a + 1) else Ico a (a + 1)

/-- An increasing sequence of intervals with union `half σ a`, each inside an open unit interval. -/
noncomputable def inner (σ : Bool) (a : ℝ) (n : ℕ) : Set ℝ :=
  bif σ then Ioc (a + 1 / (n + 1)) (a + 1) else Ico a (a + 1 - 1 / (n + 1))

/-- The centre of that open unit interval. -/
noncomputable def mid (σ : Bool) (a : ℝ) (n : ℕ) : ℝ :=
  bif σ then a + 1 / 2 + 1 / (n + 1) else a + 1 / 2 - 1 / (n + 1)

theorem inv_pos_nat (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity

theorem inner_sub (σ : Bool) (a : ℝ) (n : ℕ) (x : ℝ) (hx : x ∈ inner σ a n) :
    |x - mid σ a n| < 1 / 2 := by
  have h := inv_pos_nat n
  cases σ
  · simp only [inner, mid, Bool.cond_false, mem_Ico] at hx ⊢
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  · simp only [inner, mid, Bool.cond_true, mem_Ioc] at hx ⊢
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]

theorem inner_mono (σ : Bool) (a : ℝ) : Monotone (inner σ a) := by
  intro m n hmn x hx
  have h : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  cases σ
  · simp only [inner, Bool.cond_false, mem_Ico] at hx ⊢
    exact ⟨hx.1, by linarith [hx.2]⟩
  · simp only [inner, Bool.cond_true, mem_Ioc] at hx ⊢
    exact ⟨by linarith [hx.1], hx.2⟩

theorem mem_inner (σ : Bool) (a x : ℝ) (hx : x ∈ half σ a) : ∃ n, x ∈ inner σ a n := by
  cases σ
  · simp only [half, Bool.cond_false, mem_Ico] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < a + 1 - x by linarith [hx.2])
    refine ⟨n, ?_⟩
    simp only [inner, Bool.cond_false, mem_Ico]
    exact ⟨hx.1, by linarith⟩
  · simp only [half, Bool.cond_true, mem_Ioc] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < x - a by linarith [hx.1])
    refine ⟨n, ?_⟩
    simp only [inner, Bool.cond_true, mem_Ioc]
    exact ⟨by linarith, hx.2⟩

/-- A half-open unit cell, of any of the four kinds, has mass at most `1`. -/
theorem cell_le (μ : Measure (ℝ × ℝ))
    (hμ : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1)
    (σ τ : Bool) (a b : ℝ) : μ (half σ a ×ˢ half τ b) ≤ 1 := by
  have hsub : half σ a ×ˢ half τ b ⊆ ⋃ n, inner σ a n ×ˢ inner τ b n := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨n, hn⟩ := mem_inner σ a x hx
    obtain ⟨m, hm⟩ := mem_inner τ b y hy
    exact mem_iUnion.2 ⟨max n m, inner_mono σ a (le_max_left _ _) hn,
      inner_mono τ b (le_max_right _ _) hm⟩
  have hmono : Monotone fun n => inner σ a n ×ˢ inner τ b n := fun m n h =>
    prod_mono (inner_mono σ a h) (inner_mono τ b h)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => (measure_mono ?_).trans (hμ (mid σ a n, mid τ b n) 1 0 (by norm_num))
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have h1 := inner_sub σ a n x hx
  have h2 := inner_sub τ b n y hy
  simp only [openSq, uc, vc, mem_ofPred_eq, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨h1, h2⟩

/-- The end of `[0,k]` that the intervals `half σ n`, `n < k`, miss. -/
def missed (σ : Bool) (k : ℕ) : ℝ := bif σ then 0 else k

theorem cover_line (σ : Bool) (k : ℕ) (x : ℝ) (h0 : 0 ≤ x) (hk : x ≤ k) (hne : x ≠ missed σ k) :
    ∃ n : Fin k, x ∈ half σ (n : ℕ) := by
  cases σ
  · have hx : x < k := lt_of_le_of_ne hk hne
    refine ⟨⟨⌊x⌋₊, (Nat.floor_lt h0).2 hx⟩, ?_⟩
    exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one x⟩
  · have hx : 0 < x := lt_of_le_of_ne h0 (Ne.symm hne)
    have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx
    have hck : ⌈x⌉₊ ≤ k := Nat.ceil_le.2 hk
    have e : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc, Nat.cast_one]
    refine ⟨⟨⌈x⌉₊ - 1, by omega⟩, ?_⟩
    have h1 := Nat.ceil_lt_add_one h0
    have h2 := Nat.le_ceil x
    simp only [half, Bool.cond_true, mem_Ioc]
    rw [e]
    exact ⟨by linarith, by linarith⟩

/-- Two adjacent sides of `[0,k]²`; `true` selects the side through `0`, `false` that at `k`. -/
def twoSides (σ τ : Bool) (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ box k ∧ (p.1 = missed σ k ∨ p.2 = missed τ k)}

/-- **The excess over `k²` is at most the mass on any two adjacent sides.** -/
theorem adjacent_sides (k : ℕ) (μ : Measure (ℝ × ℝ))
    (hμ : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1)
    (σ τ : Bool) : μ (box k) ≤ (k : ENNReal) * k + μ (twoSides σ τ k) := by
  have hsub : box (k : ℝ) ⊆
      (⋃ i : Fin k × Fin k, half σ (i.1 : ℕ) ×ˢ half τ (i.2 : ℕ)) ∪ twoSides σ τ k := by
    intro p hp
    by_cases h1 : p.1 = missed σ k
    · exact .inr ⟨hp, .inl h1⟩
    by_cases h2 : p.2 = missed τ k
    · exact .inr ⟨hp, .inr h2⟩
    obtain ⟨m, hm⟩ := cover_line σ k p.1 hp.1.1 hp.1.2 h1
    obtain ⟨n, hn⟩ := cover_line τ k p.2 hp.2.1 hp.2.2 h2
    exact .inl (mem_iUnion.2 ⟨(m, n), hm, hn⟩)
  have hcells : μ (⋃ i : Fin k × Fin k, half σ (i.1 : ℕ) ×ˢ half τ (i.2 : ℕ)) ≤
      (k : ENNReal) * k := by
    calc _ ≤ ∑ i : Fin k × Fin k, μ (half σ (i.1 : ℕ) ×ˢ half τ (i.2 : ℕ)) :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : Fin k × Fin k, (1 : ENNReal) :=
          Finset.sum_le_sum fun i _ => cell_le μ hμ σ τ _ _
      _ = (k : ENNReal) * k := by simp
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left hcells _))

/-- The case of the left and bottom sides. -/
theorem side_mass (k : ℕ) (μ : Measure (ℝ × ℝ))
    (hμ : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1) :
    μ (box k) ≤ (k : ENNReal) * k + μ {p | p ∈ box k ∧ (p.1 = 0 ∨ p.2 = 0)} :=
  adjacent_sides k μ hμ true true

/-- In particular a measure without mass on the sides proves nothing beyond `k²`. -/
theorem no_side_mass (k : ℕ) (μ : Measure (ℝ × ℝ))
    (hμ : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1)
    (h0 : μ {p | p ∈ box k ∧ (p.1 = 0 ∨ p.2 = 0)} = 0) : μ (box k) ≤ (k : ENNReal) * k := by
  have h := side_mass k μ hμ
  rwa [h0, add_zero] at h

/-! ### Side mass near the corners only -/

/-- The four corners. -/
def corners (k : ℕ) : Set (ℝ × ℝ) := {p | (p.1 = 0 ∨ p.1 = k) ∧ (p.2 = 0 ∨ p.2 = k)}

/-- The points of the sides at distance at least `1` from both ends of their side. -/
def sideMiddle (k : ℕ) : Set (ℝ × ℝ) :=
  {p | ((p.1 = 0 ∨ p.1 = k) ∧ 1 ≤ p.2 ∧ p.2 ≤ k - 1) ∨
    ((p.2 = 0 ∨ p.2 = k) ∧ 1 ≤ p.1 ∧ p.1 ≤ k - 1)}

/-- The unit interval next to the end `missed σ k`. -/
def near (σ : Bool) (k : ℕ) : ℝ := bif σ then 0 else k - 1

/-- Vertical and horizontal unit leg at a corner, without its end points. -/
def vleg (σ τ : Bool) (k : ℕ) : Set (ℝ × ℝ) :=
  {missed σ k} ×ˢ Ioo (near τ k) (near τ k + 1)
def hleg (σ τ : Bool) (k : ℕ) : Set (ℝ × ℝ) :=
  Ioo (near σ k) (near σ k + 1) ×ˢ {missed τ k}

theorem missed_mem (σ : Bool) (k : ℕ) : missed σ k ∈ half (!σ) (near σ k) := by
  cases σ <;> simp [missed, near, half]

theorem Ioo_sub_half (σ : Bool) (a : ℝ) : Ioo a (a + 1) ⊆ half σ a := by
  intro x hx
  cases σ
  · exact ⟨hx.1.le, hx.2⟩
  · exact ⟨hx.1, hx.2.le⟩

theorem missed_not_mem (σ : Bool) (k : ℕ) : missed σ k ∉ Ioo (near σ k) (near σ k + 1) := by
  cases σ <;> simp [missed, near]

/-- The two legs at a corner carry together at most `1`. -/
theorem legs_le (k : ℕ) (μ : Measure (ℝ × ℝ))
    (hμ : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1)
    (σ τ : Bool) : μ (vleg σ τ k) + μ (hleg σ τ k) ≤ 1 := by
  have hd : Disjoint (vleg σ τ k) (hleg σ τ k) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨h1, _⟩ ⟨h2, _⟩
    have h1 : x = missed σ k := h1
    have h2 : x ∈ Ioo (near σ k) (near σ k + 1) := h2
    exact missed_not_mem σ k (h1 ▸ h2)
  have hm : MeasurableSet (hleg σ τ k) := measurableSet_Ioo.prod (measurableSet_singleton _)
  rw [← measure_union hd hm]
  refine (measure_mono ?_).trans (cell_le μ hμ (!σ) (!τ) (near σ k) (near τ k))
  rintro ⟨x, y⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have h1 : x = missed σ k := h1
    exact ⟨h1 ▸ missed_mem σ k, Ioo_sub_half _ _ h2⟩
  · have h2 : y = missed τ k := h2
    exact ⟨Ioo_sub_half _ _ h1, h2 ▸ missed_mem τ k⟩

/-- **Corner measures stop at `k² + 2`.** -/
theorem corner_measures_stop (k : ℕ) (μ : Measure (ℝ × ℝ))
    (hμ : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1)
    (hmid : μ (sideMiddle k) = 0) (hcor : μ (corners k) = 0) :
    μ (box k) ≤ (k : ENNReal) * k + 2 := by
  -- two adjacent sides are covered by four legs, the corners and the middles
  have key : ∀ σ τ : Bool, μ (box k) ≤ (k : ENNReal) * k +
      (μ (vleg σ true k) + μ (vleg σ false k) + (μ (hleg true τ k) + μ (hleg false τ k))) := by
    intro σ τ
    have hsub : twoSides σ τ k ⊆ (vleg σ true k ∪ vleg σ false k ∪
        (hleg true τ k ∪ hleg false τ k)) ∪ (corners k ∪ sideMiddle k) := by
      rintro ⟨x, y⟩ ⟨⟨⟨hx0, hxk⟩, ⟨hy0, hyk⟩⟩, h⟩
      have hx0 : 0 ≤ x := hx0
      have hxk : x ≤ k := hxk
      have hy0 : 0 ≤ y := hy0
      have hyk : y ≤ k := hyk
      have ends : ∀ ρ : Bool, missed ρ k = 0 ∨ missed ρ k = k := by
        intro ρ; cases ρ <;> simp [missed]
      rcases h with h | h
      · have h : x = missed σ k := h
        have hx : x = 0 ∨ x = k := h ▸ ends σ
        rcases hy0.eq_or_lt with e | hy0'
        · exact .inr (.inl ⟨hx, .inl e.symm⟩)
        rcases hyk.eq_or_lt with e | hyk'
        · exact .inr (.inl ⟨hx, .inr e⟩)
        by_cases h1 : y < 1
        · exact .inl (.inl (.inl ⟨h, by simp only [near, Bool.cond_true, mem_Ioo]; constructor <;> linarith⟩))
        by_cases h2 : (k : ℝ) - 1 < y
        · exact .inl (.inl (.inr ⟨h, by simp only [near, Bool.cond_false, mem_Ioo]; constructor <;> linarith⟩))
        · exact .inr (.inr (.inl ⟨hx, not_lt.1 h1, not_lt.1 h2⟩))
      · have h : y = missed τ k := h
        have hy : y = 0 ∨ y = k := h ▸ ends τ
        rcases hx0.eq_or_lt with e | hx0'
        · exact .inr (.inl ⟨.inl e.symm, hy⟩)
        rcases hxk.eq_or_lt with e | hxk'
        · exact .inr (.inl ⟨.inr e, hy⟩)
        by_cases h1 : x < 1
        · exact .inl (.inr (.inl ⟨by simp only [near, Bool.cond_true, mem_Ioo]; constructor <;> linarith, h⟩))
        by_cases h2 : (k : ℝ) - 1 < x
        · exact .inl (.inr (.inr ⟨by simp only [near, Bool.cond_false, mem_Ioo]; constructor <;> linarith, h⟩))
        · exact .inr (.inr (.inr ⟨hy, not_lt.1 h1, not_lt.1 h2⟩))
    have hzero : μ (corners k ∪ sideMiddle k) = 0 := measure_union_null hcor hmid
    refine (adjacent_sides k μ hμ σ τ).trans (add_le_add_right ?_ _)
    calc μ (twoSides σ τ k) ≤ μ (vleg σ true k ∪ vleg σ false k ∪ (hleg true τ k ∪ hleg false τ k))
          + μ (corners k ∪ sideMiddle k) := (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ (vleg σ true k ∪ vleg σ false k ∪ (hleg true τ k ∪ hleg false τ k)) := by
          rw [hzero, add_zero]
      _ ≤ _ := (measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) (measure_union_le _ _))
  have l1 := legs_le k μ hμ true true
  have l2 := legs_le k μ hμ true false
  have l3 := legs_le k μ hμ false true
  have l4 := legs_le k μ hμ false false
  have k1 := key true true
  have k2 := key true false
  have k3 := key false true
  have k4 := key false false
  have fin : ∀ {a b : ENNReal}, a + b ≤ 1 → a ≠ ⊤ ∧ b ≠ ⊤ := fun h =>
    ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  generalize μ (vleg true true k) = v1 at *
  generalize μ (vleg true false k) = v2 at *
  generalize μ (vleg false true k) = v3 at *
  generalize μ (vleg false false k) = v4 at *
  generalize μ (hleg true true k) = h1 at *
  generalize μ (hleg true false k) = h2 at *
  generalize μ (hleg false true k) = h3 at *
  generalize μ (hleg false false k) = h4 at *
  have hKfin : (k : ENNReal) * k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
    (ENNReal.natCast_ne_top k)
  generalize (k : ENNReal) * k = K at *
  obtain ⟨a1, b1⟩ := fin l1
  obtain ⟨a2, b2⟩ := fin l2
  obtain ⟨a3, b3⟩ := fin l3
  obtain ⟨a4, b4⟩ := fin l4
  have hMfin : μ (box k) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨a1, a2⟩,
      ENNReal.add_ne_top.2 ⟨b1, b3⟩⟩⟩) k1
  generalize μ (box k) = A at *
  lift A to NNReal using hMfin
  lift K to NNReal using hKfin
  lift v1 to NNReal using a1
  lift v2 to NNReal using a2
  lift v3 to NNReal using a3
  lift v4 to NNReal using a4
  lift h1 to NNReal using b1
  lift h2 to NNReal using b2
  lift h3 to NNReal using b3
  lift h4 to NNReal using b4
  norm_cast at l1 l2 l3 l4 k1 k2 k3 k4 ⊢
  rw [← NNReal.coe_le_coe] at l1 l2 l3 l4 k1 k2 k3 k4 ⊢
  push_cast at l1 l2 l3 l4 k1 k2 k3 k4 ⊢
  linarith

end SquareCover.SideMass

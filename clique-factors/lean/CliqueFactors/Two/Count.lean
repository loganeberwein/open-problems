import CliqueFactors.Two.Moves

/-!
# Two deficient vertices, part 4: the two counting lemmas
-/

namespace CliqueFactors

open Finset Relation
open scoped Classical

variable {α : Type*} {F : SimpleGraph α}

/-- Clique counting. If the sets `{y ∈ B0 | G z y}` are cliques and every `y` has many partners `z`,
then `t |B0| ≤ q |Z|`, strictly if some `z ∈ Z` has fewer than `q` partners and `q < t`. -/
theorem clique_count {B B0 Z : Finset α} {G : α → α → Prop} {q t : ℕ} (hB0 : B0 ⊆ B)
    (hqt : q ≤ t) (hq : 1 ≤ q)
    (hdeg : ∀ y ∈ B0, deg F B y + 1 ≤ q)
    (hy : ∀ y ∈ B0, t + 1 + deg F B y ≤ (Z.filter fun z => G z y).card + q)
    (hcl : ∀ z ∈ Z, ∀ y1 ∈ B0, ∀ y2 ∈ B0, G z y1 → G z y2 → y1 ≠ y2 → F.Adj y1 y2) :
    B0.card * t ≤ Z.card * q ∧
      (∀ z ∈ Z, (B0.filter fun y => G z y).card < q → q < t → B0.card * t < Z.card * q) := by
  set N : α → ℕ := fun z => (B0.filter fun y => G z y).card with hN
  set Z' := Z.filter fun z => 0 < N z with hZ'
  have total : ∑ z ∈ Z', ∑ _y ∈ B0.filter (fun y => G z y), (q : ℚ) / N z = Z'.card * q := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have : (N z : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mem_filter.1 hz).2.ne'
    rw [sum_const, nsmul_eq_mul]
    change (N z : ℚ) * (q / N z) = q
    field_simp
  have swap : ∑ z ∈ Z', ∑ _y ∈ B0.filter (fun y => G z y), (q : ℚ) / N z
      = ∑ y ∈ B0, ∑ z ∈ Z.filter (fun z => G z y), (q : ℚ) / N z := by
    refine sum_comm' fun z y => ?_
    simp only [hZ', mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, card_pos.2 ⟨y, mem_filter.2 ⟨h3, h2⟩⟩⟩, h3, h2⟩
  have hqQ : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have htq' : (q : ℚ) ≤ t := by exact_mod_cast hqt
  have each : ∀ y ∈ B0, (t : ℚ) ≤ ∑ z ∈ Z.filter (fun z => G z y), (q : ℚ) / N z ∧
      (∀ z ∈ Z, G z y → N z < q → q < t →
        (t : ℚ) < ∑ z ∈ Z.filter (fun z => G z y), (q : ℚ) / N z) := by
    intro y hyB
    have h5 := hy y hyB
    set Sy := Z.filter (fun z => G z y) with hSy
    have hd := hdeg y hyB
    have hne : Sy.Nonempty := card_pos.1 (by omega)
    obtain ⟨z0, hz0, hmax⟩ := exists_max_image Sy N hne
    have mem_N : ∀ z ∈ Sy, y ∈ B0.filter (fun y => G z y) := fun z hz =>
      mem_filter.2 ⟨hyB, (mem_filter.1 hz).2⟩
    have hpos : ∀ z ∈ Sy, 0 < N z := fun z hz => card_pos.2 ⟨y, mem_N z hz⟩
    set C := N z0 with hC
    have hC1 : 1 ≤ C := hpos z0 hz0
    have hCd : C ≤ deg F B y + 1 := by
      have hsub : (B0.filter (fun y => G z0 y)).erase y ⊆ B.filter (F.Adj y) := by
        intro y' hy'
        obtain ⟨hne', hy'⟩ := mem_erase.1 hy'
        obtain ⟨h1, h2⟩ := mem_filter.1 hy'
        exact mem_filter.2 ⟨hB0 h1, hcl z0 (mem_filter.1 hz0).1 y hyB y' h1
          (mem_filter.1 hz0).2 h2 hne'.symm⟩
      have h1 : ((B0.filter (fun y => G z0 y)).erase y).card ≤ deg F B y := card_le_card hsub
      rw [card_erase_of_mem (mem_N z0 hz0)] at h1
      change N z0 - 1 ≤ _ at h1
      omega
    have hCq : C ≤ q := hCd.trans hd
    have hCpos : (0 : ℚ) < C := by exact_mod_cast hC1
    have term : ∀ z ∈ Sy, (q : ℚ) / C ≤ (q : ℚ) / N z := fun z hz =>
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 (hpos z hz))
        (Nat.cast_le.2 (hmax z hz))
    have h1 : (Sy.card : ℚ) * (q / C) ≤ ∑ z ∈ Sy, (q : ℚ) / N z := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum term
    have h2' : (t : ℚ) + C ≤ Sy.card + q := by
      have h2 : t + C ≤ Sy.card + q := by omega
      exact_mod_cast h2
    have hCq' : (C : ℚ) ≤ q := by exact_mod_cast hCq
    have h3 : (t : ℚ) ≤ Sy.card * (q / C) := by
      rw [mul_div_assoc', le_div_iff₀ hCpos]
      nlinarith [mul_nonneg (sub_nonneg.2 htq') (sub_nonneg.2 hCq'),
        mul_nonneg (sub_nonneg.2 h2') (Nat.cast_nonneg (α := ℚ) q)]
    refine ⟨h3.trans h1, fun z hz hzy hzq hlt => ?_⟩
    have hlt' : (q : ℚ) < t := by exact_mod_cast hlt
    by_cases hCeq : C = q
    · refine lt_of_le_of_lt h3 ?_
      rw [← nsmul_eq_mul, ← sum_const]
      have hzS : z ∈ Sy := mem_filter.2 ⟨hz, hzy⟩
      refine sum_lt_sum term ⟨z, hzS, ?_⟩
      refine div_lt_div_of_pos_left (by linarith) (Nat.cast_pos.2 (hpos z hzS)) ?_
      exact Nat.cast_lt.2 (hCeq ▸ hzq)
    · refine lt_of_lt_of_le ?_ h1
      have hClt : (C : ℚ) < q := by exact_mod_cast lt_of_le_of_ne hCq hCeq
      rw [mul_div_assoc', lt_div_iff₀ hCpos]
      nlinarith [mul_pos (sub_pos.2 hlt') (sub_pos.2 hClt),
        mul_nonneg (sub_nonneg.2 h2') (Nat.cast_nonneg (α := ℚ) q)]
  have hZZ : (Z'.card : ℚ) ≤ Z.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have low : (B0.card : ℚ) * t ≤ Z'.card * q := by
    rw [← total, swap, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => (each y hy).1
  constructor
  · have : (B0.card : ℚ) * t ≤ Z.card * q :=
      low.trans (mul_le_mul_of_nonneg_right hZZ (Nat.cast_nonneg _))
    exact_mod_cast this
  · intro z hz hzq hlt
    have : (B0.card : ℚ) * t < Z.card * q := by
      by_cases h0 : N z = 0
      · refine lt_of_le_of_lt low (mul_lt_mul_of_pos_right ?_ (by linarith))
        have : Z' ⊂ Z := (filter_ssubset).2 ⟨z, hz, by change ¬ 0 < N z; omega⟩
        exact_mod_cast card_lt_card this
      · obtain ⟨y, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
        obtain ⟨hyB, hzy⟩ := mem_filter.1 hy
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hZZ (Nat.cast_nonneg _))
        rw [← total, swap, ← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum (fun y hy => (each y hy).1) ⟨y, hyB, (each y hyB).2 z hz hzy hzq hlt⟩
    exact_mod_cast this

/-- `z` is the only neighbour of `y` in `V` -/
def SoloIn (F : SimpleGraph α) (V : Finset α) (z y : α) : Prop :=
  F.Adj y z ∧ ∀ w ∈ V, F.Adj y w → w = z

/-- Counting edges into one class: a solo edge counts twice. -/
theorem half_count {B V : Finset α} (Ex : α → Prop) (hnb : ∀ y ∈ B, ∃ w ∈ V, F.Adj y w) :
    2 * B.card ≤ ∑ z ∈ V, (deg F B z + (B.filter fun y => SoloIn F V z y ∧ ¬ Ex y).card)
      + (B.filter Ex).card := by
  have e1 : ∑ z ∈ V, (deg F B z + (B.filter fun y => SoloIn F V z y ∧ ¬ Ex y).card)
      = ∑ y ∈ B, ((V.filter (F.Adj y)).card + (V.filter fun z => SoloIn F V z y ∧ ¬ Ex y).card) := by
    rw [sum_add_distrib, sum_add_distrib]
    congr 1
    · exact (sum_nb_comm B V).symm
    · simp only [card_filter]
      exact sum_comm
  rw [e1, card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨w, hw, hadj⟩ := hnb y hy
  have h1 : 1 ≤ (V.filter (F.Adj y)).card := card_pos.2 ⟨w, mem_filter.2 ⟨hw, hadj⟩⟩
  by_cases hex : Ex y
  · rw [if_pos hex]; omega
  by_contra hlt
  have h2 : (V.filter (F.Adj y)).card ≤ 1 := by omega
  have : w ∈ V.filter fun z => SoloIn F V z y ∧ ¬ Ex y :=
    mem_filter.2 ⟨hw, ⟨hadj, fun v hv hyv => card_le_one.1 h2 v (mem_filter.2 ⟨hv, hyv⟩) w
      (mem_filter.2 ⟨hw, hadj⟩)⟩, hex⟩
  have := card_pos.2 ⟨w, this⟩
  omega

end CliqueFactors

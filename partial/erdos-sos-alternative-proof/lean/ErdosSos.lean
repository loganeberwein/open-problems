import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# A weighted vertex form of the Erdős–Sós theorem

The Erdős–Sós theorem was first proved by GPT-6 Astra (September 2026) and first formalised by
T. Adamczewski.  This file formalises a different induction statement (`weighted_failure_bound`)
and deduces the theorem from it.  Random orderings are replaced by sums over subsets: a uniformly
random `s`-subset of `X` equals `Y` with probability `1 / (#X).choose s`, so the expected hitting
time of an up-closed family `P` is `hit X P`.
-/

open Finset
open scoped Classical

namespace ErdosSos

variable {V : Type*}

/-! ### Binomial weights -/

/-- `w N y = 1 / C(N, y)`. -/
noncomputable def w (N y : ℕ) : ℚ := 1 / (N.choose y : ℚ)

lemma w_nonneg (N y : ℕ) : 0 ≤ w N y := by unfold w; positivity

lemma w_zero (N : ℕ) : w N 0 = 1 := by simp [w]

lemma w_succ_succ {M k : ℕ} (hk : k ≤ M) :
    ((k : ℚ) + 1) * w M k = ((M : ℚ) + 1) * w (M + 1) (k + 1) := by
  have h1 : (0 : ℚ) < M.choose k := by exact_mod_cast Nat.choose_pos hk
  have h2 : (0 : ℚ) < (M + 1).choose (k + 1) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hk)
  have h := Nat.add_one_mul_choose_eq M k
  have h' : ((M : ℚ) + 1) * M.choose k = (M + 1).choose (k + 1) * ((k : ℚ) + 1) := by
    exact_mod_cast h
  unfold w
  rw [mul_one_div, mul_one_div, div_eq_div_iff h1.ne' h2.ne']
  linarith

lemma w_succ_left {M k : ℕ} (hk : k ≤ M) :
    ((M : ℚ) + 1 - k) * w M k = ((M : ℚ) + 1) * w (M + 1) k := by
  have h1 : (0 : ℚ) < M.choose k := by exact_mod_cast Nat.choose_pos hk
  have h2 : (0 : ℚ) < (M + 1).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_succ_of_le hk)
  have h := Nat.choose_mul_succ_eq M k
  have h' : (M.choose k : ℚ) * ((M : ℚ) + 1) = (M + 1).choose k * ((M : ℚ) + 1 - k) := by
    have h3 : ((M + 1 - k : ℕ) : ℚ) = (M : ℚ) + 1 - k := by
      rw [Nat.cast_sub (Nat.le_succ_of_le hk)]; push_cast; ring
    rw [← h3]; exact_mod_cast h
  unfold w
  rw [mul_one_div, mul_one_div, div_eq_div_iff h1.ne' h2.ne']
  linarith

/-- `(N - y) / C(N, y+1) = (y + 1) / C(N, y)` for `y < N`. -/
lemma w_step {N y : ℕ} (hy : y < N) :
    ((N : ℚ) - y) * w N (y + 1) = ((y : ℚ) + 1) * w N y := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hk : y ≤ M := by omega
  have e1 := w_succ_succ hk
  have e2 := w_succ_left hk
  have hM : ((M : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hM
  push_cast
  linear_combination (-((M : ℚ) + 1 - y)) * e1 + ((y : ℚ) + 1) * e2

/-! ### Hitting times of families of sets -/

/-- Indicator that `P` fails. -/
noncomputable def ind (p : Prop) : ℚ := if p then 0 else 1

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_anti {p q : Prop} (h : p → q) : ind q ≤ ind p := by
  unfold ind
  by_cases hp : p
  · simp [hp, h hp]
  · by_cases hq : q <;> simp [hp, hq]

/-- Expected first time at which a uniformly random ordering of `X` reveals a set satisfying `P`
(equal to `#X + 1` if this never happens). -/
noncomputable def hit (X : Finset V) (P : Finset V → Prop) : ℚ :=
  ∑ Y ∈ X.powerset, ind (P Y) * w #X #Y

/-- `P` is closed under supersets. -/
def Up (P : Finset V → Prop) : Prop := ∀ ⦃Y Z⦄, Y ⊆ Z → P Y → P Z

lemma hit_nonneg (X : Finset V) (P : Finset V → Prop) : 0 ≤ hit X P :=
  sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (w_nonneg _ _)

lemma hit_anti {X : Finset V} {P Q : Finset V → Prop} (h : ∀ Y ⊆ X, P Y → Q Y) :
    hit X Q ≤ hit X P :=
  sum_le_sum fun Y hY =>
    mul_le_mul_of_nonneg_right (ind_anti (h Y (mem_powerset.1 hY))) (w_nonneg _ _)

lemma sum_insert_powerset {X : Finset V} {x : V} (hx : x ∈ X) (f : Finset V → ℚ) :
    ∑ Y ∈ (X.erase x).powerset, f (insert x Y) = ∑ Z ∈ X.powerset with x ∈ Z, f Z := by
  refine sum_nbij' (fun Y => insert x Y) (fun Z => Z.erase x) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    simp only [mem_filter, mem_powerset, mem_insert, true_or, and_true]
    exact insert_subset hx ((mem_powerset.1 hY).trans (erase_subset _ _))
  · intro Z hZ
    simp only [mem_filter, mem_powerset] at hZ
    exact mem_powerset.2 (erase_subset_erase _ hZ.1)
  · intro Y hY
    exact erase_insert fun h => notMem_erase x X (mem_powerset.1 hY h)
  · intro Z hZ
    exact insert_erase (mem_filter.1 hZ).2
  · intro Y _; rfl

lemma sum_split {X : Finset V} {x : V} (hx : x ∈ X) (f : Finset V → ℚ) :
    ∑ Z ∈ X.powerset, f Z =
      ∑ Y ∈ (X.erase x).powerset, f Y + ∑ Y ∈ (X.erase x).powerset, f (insert x Y) := by
  rw [sum_insert_powerset hx, ← sum_filter_not_add_sum_filter X.powerset (fun Z => x ∈ Z)]
  congr 1
  apply sum_congr _ fun _ _ => rfl
  ext Z
  simp only [mem_filter, mem_powerset, subset_erase]

lemma sum_swap_out (X : Finset V) (g : V → Finset V → ℚ) :
    ∑ x ∈ X, ∑ Y ∈ (X.erase x).powerset, g x Y = ∑ Z ∈ X.powerset, ∑ x ∈ X \ Z, g x Z := by
  apply sum_comm'
  intro x Y
  simp only [mem_powerset, subset_erase, mem_sdiff]
  tauto

lemma sum_swap_in (X : Finset V) (g : V → Finset V → ℚ) :
    ∑ x ∈ X, ∑ Y ∈ (X.erase x).powerset, g x (insert x Y) =
      ∑ Z ∈ X.powerset, ∑ x ∈ Z, g x Z := by
  rw [sum_congr rfl fun x hx => sum_insert_powerset hx (g x)]
  apply sum_comm'
  intro x Y
  simp only [mem_powerset, mem_filter]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2 h1, h2, h1⟩

lemma hit_empty (P : Finset V → Prop) : hit ∅ P = ind (P ∅) := by simp [hit, w]

/-- First-step decomposition. -/
lemma hit_rec {X : Finset V} (hX : X.Nonempty) (P : Finset V → Prop) :
    hit X P = ind (P ∅) + (∑ x ∈ X, hit (X.erase x) fun Y => P (insert x Y)) / #X := by
  obtain ⟨M, hM⟩ : ∃ M, #X = M + 1 := ⟨#X - 1, by have := hX.card_pos; omega⟩
  have e : ∑ x ∈ X, hit (X.erase x) (fun Y => P (insert x Y)) =
      ∑ x ∈ X, ∑ Y ∈ (X.erase x).powerset,
        (fun (_ : V) (Z : Finset V) => ind (P Z) * w M (#Z - 1)) x (insert x Y) := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun Y hY => ?_
    have hxY : x ∉ Y := fun h => notMem_erase x X (mem_powerset.1 hY h)
    simp only [card_insert_of_notMem hxY, card_erase_of_mem hx, hM, Nat.add_sub_cancel]
  have e' := e.trans (sum_swap_in X fun _ Z => ind (P Z) * w M (#Z - 1))
  rw [e', sum_div, ← sum_erase_add _ _ (empty_mem_powerset X)]
  unfold hit
  rw [← sum_erase_add _ _ (empty_mem_powerset X)]
  simp only [sum_empty, zero_div, add_zero, card_empty, w_zero, mul_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun Z hZ => ?_
  obtain ⟨hZ0, hZX⟩ := mem_erase.1 hZ
  obtain ⟨k, hk⟩ : ∃ k, #Z = k + 1 :=
    ⟨#Z - 1, by have := card_ne_zero.2 (ne_empty_iff_nonempty.1 hZ0); omega⟩
  have hle := card_le_card (mem_powerset.1 hZX)
  have hkM : k ≤ M := by omega
  have h := w_succ_succ hkM
  have hM0 : ((M : ℚ) + 1) ≠ 0 := by positivity
  rw [sum_const, hM, hk, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  rw [eq_div_iff hM0]
  linear_combination (-ind (P Z)) * h

/-- Averaging over the deletion of one point does not increase the hitting time. -/
lemma hit_restrict {X : Finset V} (hX : X.Nonempty) (P : Finset V → Prop) :
    (∑ x ∈ X, hit (X.erase x) P) / #X ≤ hit X P := by
  obtain ⟨M, hM⟩ : ∃ M, #X = M + 1 := ⟨#X - 1, by have := hX.card_pos; omega⟩
  have e : ∑ x ∈ X, hit (X.erase x) P =
      ∑ x ∈ X, ∑ Y ∈ (X.erase x).powerset,
        (fun (_ : V) (Z : Finset V) => ind (P Z) * w M #Z) x Y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun Y _ => ?_
    simp only [card_erase_of_mem hx, hM, Nat.add_sub_cancel]
  rw [e, sum_swap_out, sum_div]
  refine sum_le_sum fun Z hZ => ?_
  have hZX := mem_powerset.1 hZ
  have hle := card_le_card hZX
  have hM0 : (0 : ℚ) < (M : ℚ) + 1 := by positivity
  rw [sum_const, card_sdiff_of_subset hZX, hM, nsmul_eq_mul]
  push_cast
  rw [div_le_iff₀ hM0]
  rcases Nat.lt_or_ge #Z (M + 1) with hlt | hge
  · have hkM : #Z ≤ M := by omega
    have h := w_succ_left hkM
    have hc : ((M + 1 - #Z : ℕ) : ℚ) = (M : ℚ) + 1 - #Z := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]
    apply le_of_eq
    linear_combination ind (P Z) * h
  · have : M + 1 - #Z = 0 := by omega
    rw [this]
    have := mul_nonneg (mul_nonneg (ind_nonneg (P Z)) (w_nonneg (M + 1) #Z)) hM0.le
    simpa using this

/-! ### Gluing -/

/-- `P` and `Q` hold on disjoint subsets. -/
def Glue (P Q : Finset V → Prop) (Y : Finset V) : Prop :=
  ∃ Y₁ Y₂, Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ ⊆ Y ∧ P Y₁ ∧ Q Y₂

lemma Glue.up (P Q : Finset V → Prop) : Up (Glue P Q) := by
  rintro Y Z hYZ ⟨A, B, h1, h2, h3, h4⟩
  exact ⟨A, B, h1, h2.trans hYZ, h3, h4⟩

/-- **Lemma G.** Hitting times are subadditive under disjoint occurrence. -/
theorem hit_glue (X : Finset V) (P Q : Finset V → Prop) :
    hit X (Glue P Q) ≤ hit X P + hit X Q := by
  induction X using Finset.strongInduction generalizing Q with
  | H X ih =>
    by_cases hQ : Q ∅
    · have : hit X (Glue P Q) ≤ hit X P :=
        hit_anti fun Y _ hY => ⟨Y, ∅, disjoint_empty_right _, by simp, hY, hQ⟩
      linarith [hit_nonneg X Q]
    · rcases X.eq_empty_or_nonempty with rfl | hX
      · have h1 := ind_le_one (Glue P Q ∅)
        have h2 := ind_nonneg (P ∅)
        have h3 : ind (Q ∅) = 1 := by simp [ind, hQ]
        simp only [hit_empty]; linarith
      · have hc : (0 : ℚ) < #X := by exact_mod_cast hX.card_pos
        have step : ∑ x ∈ X, hit (X.erase x) (fun Y => Glue P Q (insert x Y)) ≤
            ∑ x ∈ X, (hit (X.erase x) P + hit (X.erase x) fun Y => Q (insert x Y)) := by
          refine sum_le_sum fun x hx => ?_
          refine le_trans (hit_anti ?_) (ih _ (erase_ssubset hx) fun Y => Q (insert x Y))
          rintro Y hY ⟨A, B, h1, h2, h3, h4⟩
          have hxA : x ∉ A := fun h =>
            notMem_erase x X (hY (h2 (mem_union_left _ h)))
          refine ⟨A, insert x B, disjoint_insert_right.2 ⟨hxA, h1⟩, ?_, h3, h4⟩
          rw [union_insert]
          exact insert_subset_insert _ h2
        rw [sum_add_distrib] at step
        have step' := div_le_div_of_nonneg_right step hc.le
        rw [add_div] at step'
        have r := hit_restrict hX P
        have e1 := hit_rec hX (Glue P Q)
        have e2 := hit_rec hX Q
        have h1 := ind_le_one (Glue P Q ∅)
        have h3 : ind (Q ∅) = 1 := by simp [ind, hQ]
        linarith

/-! ### The two planting inequalities -/

/-- Deleted-point sum occurring in Lemmas A and B. -/
noncomputable def del (X : Finset V) (P : Finset V → Prop) (v : V) : ℚ :=
  ∑ Z ∈ (X.erase v).powerset, ind (P Z) * (w #X #Z + w #X (#Z + 1))

lemma hit_le_del {X : Finset V} {P : Finset V → Prop} (hP : Up P) {v : V} (hv : v ∈ X) :
    hit X P ≤ del X P v := by
  unfold hit del
  rw [sum_split hv, ← sum_add_distrib]
  refine sum_le_sum fun Y hY => ?_
  have hvY : v ∉ Y := fun h => notMem_erase v X (mem_powerset.1 hY h)
  rw [card_insert_of_notMem hvY, mul_add]
  have := mul_le_mul_of_nonneg_right (ind_anti (hP (subset_insert v Y))) (w_nonneg #X (#Y + 1))
  linarith

lemma sum_del_le (X : Finset V) (P : Finset V → Prop) :
    ∑ v ∈ X, del X P v ≤ ((#X : ℚ) + 1) * hit X P := by
  unfold del hit
  rw [sum_swap_out X fun _ Z => ind (P Z) * (w #X #Z + w #X (#Z + 1)), mul_sum]
  refine sum_le_sum fun Z hZ => ?_
  have hZX := mem_powerset.1 hZ
  have hle := card_le_card hZX
  rw [sum_const, card_sdiff_of_subset hZX, nsmul_eq_mul, Nat.cast_sub hle]
  rcases Nat.lt_or_ge #Z #X with hlt | hge
  · have h := w_step hlt
    apply le_of_eq
    linear_combination ind (P Z) * h
  · have : #Z = #X := le_antisymm hle hge
    rw [this, sub_self, zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (ind_nonneg _) (w_nonneg _ _))

/-- **Lemma A.** -/
theorem planting_A {X A : Finset V} {P : Finset V → Prop} (hP : Up P) (hA : A ⊆ X) :
    ∑ v ∈ A, del X P v ≤ ((#A : ℚ) + 1) * hit X P := by
  have h1 := sum_del_le X P
  rw [← sum_sdiff hA] at h1
  have h2 : ((#X : ℚ) - #A) * hit X P ≤ ∑ v ∈ X \ A, del X P v := by
    have : ∑ v ∈ X \ A, hit X P ≤ ∑ v ∈ X \ A, del X P v :=
      sum_le_sum fun v hv => hit_le_del hP (mem_sdiff.1 hv).1
    rw [sum_const, card_sdiff_of_subset hA, nsmul_eq_mul, Nat.cast_sub (card_le_card hA)] at this
    exact this
  linarith

/-- **Lemma B.** -/
theorem planting_B {X M : Finset V} {P : Finset V → Prop} (hP : Up P) {v : V} (hv : v ∈ X)
    (hM : M ⊆ X.erase v) :
    ∑ Z ∈ (X.erase v).powerset,
        ind (P Z) * (((#M : ℚ) + 2) / ((#(Z ∩ M) : ℚ) + 1) * w #X (#Z + 1)) ≤ del X P v := by
  set X' := X.erase v with hX'
  set c : Finset V → ℚ := fun Y => w #X (#Y + 1) / ((#(Y ∩ M) : ℚ) + 1) with hc
  have hcard : #X' + 1 = #X := card_erase_add_one hv
  -- pointwise identity: the summand is a divergence of a flow along points outside `M`
  have key : ∀ Y ∈ X'.powerset,
      ind (P Y) * (((#M : ℚ) + 2) / ((#(Y ∩ M) : ℚ) + 1) * w #X (#Y + 1)) =
        ind (P Y) * (w #X #Y + w #X (#Y + 1)) - ∑ x ∈ (X' \ M) \ Y, ind (P Y) * c Y
          + ∑ x ∈ Y \ M, ind (P Y) * c (Y.erase x) := by
    intro Y hY
    have hYX := mem_powerset.1 hY
    have hYlt : #Y < #X := by have := card_le_card hYX; omega
    have e1 : ∑ x ∈ Y \ M, ind (P Y) * c (Y.erase x) =
        (#(Y \ M) : ℚ) * (ind (P Y) * (w #X #Y / ((#(Y ∩ M) : ℚ) + 1))) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hxY, hxM⟩ := mem_sdiff.1 hx
      have a1 : #(Y.erase x) + 1 = #Y := card_erase_add_one hxY
      have a2 : Y.erase x ∩ M = Y ∩ M := by
        ext z; simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨⟨fun e => hxM (e ▸ h'), h⟩, h'⟩
      simp only [hc, a1, a2]
    rw [e1, sum_const, nsmul_eq_mul]
    have n1 : #(Y ∩ M) + #(Y \ M) = #Y := card_inter_add_card_sdiff Y M
    have n2 : #((X' \ M) \ Y) + #(Y \ M) + #M = #X' := by
      have b1 : #(X' \ M) + #M = #X' := card_sdiff_add_card_eq_card hM
      have b2 : Y \ M ⊆ X' \ M := sdiff_subset_sdiff hYX le_rfl
      have b3 : #((X' \ M) \ (Y \ M)) + #(Y \ M) = #(X' \ M) := card_sdiff_add_card_eq_card b2
      have b4 : (X' \ M) \ (Y \ M) = (X' \ M) \ Y := by
        ext z; simp only [mem_sdiff]; tauto
      rw [b4] at b3; omega
    have q1 : (#(Y \ M) : ℚ) = #Y - #(Y ∩ M) := by
      have : (#(Y ∩ M) : ℚ) + #(Y \ M) = #Y := by exact_mod_cast n1
      linarith
    have q2 : (#((X' \ M) \ Y) : ℚ) = #X - 1 - #M - (#Y - #(Y ∩ M)) := by
      have h1 : (#((X' \ M) \ Y) : ℚ) + #(Y \ M) + #M = #X' := by exact_mod_cast n2
      have h2 : (#X' : ℚ) + 1 = #X := by exact_mod_cast hcard
      linarith
    have hs := w_step hYlt
    have hq : ((#(Y ∩ M) : ℚ) + 1) ≠ 0 := by positivity
    rw [q1, q2]
    simp only [hc]
    field_simp
    linear_combination ind (P Y) * hs
  rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib]
  have flow : ∑ Y ∈ X'.powerset, ∑ x ∈ Y \ M, ind (P Y) * c (Y.erase x) ≤
      ∑ Y ∈ X'.powerset, ∑ x ∈ (X' \ M) \ Y, ind (P Y) * c Y := by
    have s1 : ∑ Y ∈ X'.powerset, ∑ x ∈ Y \ M, ind (P Y) * c (Y.erase x) =
        ∑ x ∈ X' \ M, ∑ Y ∈ X'.powerset with x ∈ Y, ind (P Y) * c (Y.erase x) := by
      apply sum_comm'
      intro Y x
      simp only [mem_powerset, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h1 h2, h3⟩
      · rintro ⟨⟨h1, h2⟩, _, h3⟩; exact ⟨h1, h2, h3⟩
    have s2 : ∑ Y ∈ X'.powerset, ∑ x ∈ (X' \ M) \ Y, ind (P Y) * c Y =
        ∑ x ∈ X' \ M, ∑ Y ∈ (X'.erase x).powerset, ind (P Y) * c Y := by
      apply sum_comm'
      intro Y x
      simp only [mem_powerset, mem_sdiff, subset_erase]
      tauto
    rw [s1, s2]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_insert_powerset (mem_sdiff.1 hx).1 fun Y => ind (P Y) * c (Y.erase x)]
    refine sum_le_sum fun Y hY => ?_
    have hxY : x ∉ Y := fun h => notMem_erase x X' (mem_powerset.1 hY h)
    rw [erase_insert hxY]
    have : 0 ≤ c Y := div_nonneg (w_nonneg _ _) (by positivity)
    exact mul_le_mul_of_nonneg_right (ind_anti (hP (subset_insert x Y))) this
  unfold del
  linarith

/-- Expected time until the first element of `A` appears. -/
theorem hit_inter (X A : Finset V) (hA : A ⊆ X) :
    hit X (fun Y => (Y ∩ A).Nonempty) = ((#X : ℚ) + 1) / ((#A : ℚ) + 1) := by
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hX
    · obtain rfl := subset_empty.1 hA
      simp [hit_empty, ind]
    · have hc : (0 : ℚ) < #X := by exact_mod_cast hX.card_pos
      have hA0 : ((#A : ℚ) + 1) ≠ 0 := by positivity
      rw [hit_rec hX, ← sum_sdiff hA]
      have z : ∑ x ∈ A, hit (X.erase x) (fun Y => (insert x Y ∩ A).Nonempty) = 0 := by
        refine sum_eq_zero fun x hx => sum_eq_zero fun Y _ => ?_
        have : (insert x Y ∩ A).Nonempty := ⟨x, mem_inter.2 ⟨mem_insert_self _ _, hx⟩⟩
        simp [ind, this]
      have y : ∑ x ∈ X \ A, hit (X.erase x) (fun Y => (insert x Y ∩ A).Nonempty) =
          ∑ x ∈ X \ A, (#X : ℚ) / ((#A : ℚ) + 1) := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hxX, hxA⟩ := mem_sdiff.1 hx
        have e : (fun Y : Finset V => (insert x Y ∩ A).Nonempty) =
            fun Y => (Y ∩ A).Nonempty := by
          funext Y; rw [insert_inter_of_notMem hxA]
        have hc' : (#(X.erase x) : ℚ) + 1 = #X := by exact_mod_cast card_erase_add_one hxX
        rw [e, ih _ (erase_ssubset hxX) (subset_erase.2 ⟨hA, hxA⟩), hc']
      rw [z, y, sum_const, card_sdiff_of_subset hA, nsmul_eq_mul, Nat.cast_sub (card_le_card hA)]
      have : ind ((∅ : Finset V) ∩ A).Nonempty = 1 := by simp [ind]
      rw [this]
      field_simp
      ring

/-! ### Graphs -/

section Graph
variable [Fintype V] (G : SimpleGraph V)

/-- Some neighbour `u ∈ Y` of `v` satisfies `R u` on `Y \ {u}`. -/
def Plant (R : V → Finset V → Prop) (v : V) (Y : Finset V) : Prop :=
  ∃ u ∈ Y, G.Adj v u ∧ R u (Y.erase u)

omit [Fintype V] in
lemma Plant.up {R : V → Finset V → Prop} (hR : ∀ u, Up (R u)) (v : V) : Up (Plant G R v) := by
  rintro Y Z hYZ ⟨u, h1, h2, h3⟩
  exact ⟨u, hYZ h1, h2, hR u (erase_subset_erase _ hYZ) h3⟩

/-- The weighted failure sum `∑ᵥ (d(v) + 1) · E[hitting time at v]`. -/
noncomputable def Q (R : V → Finset V → Prop) : ℚ :=
  ∑ v, ((G.degree v : ℚ) + 1) * hit (univ.erase v) (R v)

lemma nbr_subset (v : V) : G.neighborFinset v ⊆ univ.erase v := by
  intro u hu
  exact mem_erase.2 ⟨((G.mem_neighborFinset v u).1 hu).ne', mem_univ _⟩

/-- **Lemma P.** Planting costs at most `n²` (that is, `n` after dividing by `n`). -/
theorem Q_plant {R : V → Finset V → Prop} (hR : ∀ u, Up (R u)) :
    Q G (Plant G R) ≤ Q G R + (Fintype.card V : ℚ) ^ 2 := by
  set n := Fintype.card V with hn
  have hcard : ∀ v : V, #(univ.erase v) = n - 1 := fun v => by
    rw [card_erase_of_mem (mem_univ v), card_univ]
  set T : V → V → ℚ := fun v u =>
    ∑ Z ∈ ((univ.erase u).erase v).powerset, ind (R u Z) *
      (((G.degree v : ℚ) + 1) / ((#(Z ∩ (G.neighborFinset v).erase u) : ℚ) + 1)
        * w (n - 1) (#Z + 1)) with hT
  -- picking a uniformly random neighbour
  have pick : ∀ v : V, ((G.degree v : ℚ) + 1) * hit (univ.erase v) (Plant G R v) ≤
      (n : ℚ) + ∑ u ∈ G.neighborFinset v, T v u := by
    intro v
    set D := G.neighborFinset v with hD
    have hdeg : (#D : ℚ) = G.degree v := by rw [hD, G.card_neighborFinset_eq_degree]
    have pt : ∀ Y ∈ (univ.erase v).powerset,
        ind (Plant G R v Y) * w (n - 1) #Y ≤ ind (Y ∩ D).Nonempty * w (n - 1) #Y +
          ∑ u ∈ Y ∩ D, ind (R u (Y.erase u)) * (w (n - 1) #Y / #(Y ∩ D)) := by
      intro Y _
      have hw := w_nonneg (n - 1) #Y
      have nn : 0 ≤ ∑ u ∈ Y ∩ D, ind (R u (Y.erase u)) * (w (n - 1) #Y / #(Y ∩ D)) :=
        sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (div_nonneg hw (by positivity))
      by_cases hp : Plant G R v Y
      · have : ind (Plant G R v Y) = 0 := by simp [ind, hp]
        rw [this, zero_mul]
        exact add_nonneg (mul_nonneg (ind_nonneg _) hw) nn
      · have h1 : ind (Plant G R v Y) = 1 := by simp [ind, hp]
        by_cases hne : (Y ∩ D).Nonempty
        · have h2 : ind (Y ∩ D).Nonempty = 0 := by simp [ind, hne]
          have h3 : ∑ u ∈ Y ∩ D, ind (R u (Y.erase u)) * (w (n - 1) #Y / #(Y ∩ D)) =
              ∑ u ∈ Y ∩ D, w (n - 1) #Y / #(Y ∩ D) := by
            refine sum_congr rfl fun u hu => ?_
            obtain ⟨hu1, hu2⟩ := mem_inter.1 hu
            have : ¬ R u (Y.erase u) := fun h =>
              hp ⟨u, hu1, (G.mem_neighborFinset v u).1 hu2, h⟩
            simp [ind, this]
          have hpos : (#(Y ∩ D) : ℚ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
          rw [h1, h2, h3, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos]
          linarith
        · have h2 : ind (Y ∩ D).Nonempty = 1 := by simp [ind, hne]
          rw [h1, h2]; linarith
    have s := sum_le_sum pt
    rw [sum_add_distrib] at s
    have first : ∑ Y ∈ (univ.erase v).powerset, ind (Y ∩ D).Nonempty * w (n - 1) #Y =
        (n : ℚ) / ((G.degree v : ℚ) + 1) := by
      have h := hit_inter (univ.erase v) D (nbr_subset G v)
      have hc : (#(univ.erase v) : ℚ) + 1 = n := by
        exact_mod_cast (card_erase_add_one (mem_univ v)).trans card_univ
      rw [hc, hdeg] at h
      rw [← h]; unfold hit; rw [hcard v]
    have second : ((G.degree v : ℚ) + 1) * ∑ Y ∈ (univ.erase v).powerset,
        ∑ u ∈ Y ∩ D, ind (R u (Y.erase u)) * (w (n - 1) #Y / #(Y ∩ D)) =
          ∑ u ∈ D, T v u := by
      have c1 : ∑ Y ∈ (univ.erase v).powerset,
          ∑ u ∈ Y ∩ D, ind (R u (Y.erase u)) * (w (n - 1) #Y / #(Y ∩ D)) =
          ∑ u ∈ D, ∑ Y ∈ (univ.erase v).powerset with u ∈ Y,
            ind (R u (Y.erase u)) * (w (n - 1) #Y / #(Y ∩ D)) := by
        apply sum_comm'
        intro Y u
        simp only [mem_powerset, mem_inter, mem_filter]
        tauto
      rw [c1, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      have huv : u ∈ univ.erase v := nbr_subset G v hu
      rw [← sum_insert_powerset huv
        fun Y => ind (R u (Y.erase u)) * (w (n - 1) #Y / #(Y ∩ D)), mul_sum, hT]
      simp only
      rw [erase_right_comm]
      refine sum_congr rfl fun Z hZ => ?_
      have huZ : u ∉ Z := fun h => by
        have := mem_powerset.1 hZ h
        simp at this
      have i1 : insert u Z ∩ D = insert u (Z ∩ D.erase u) := by
        ext z; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact Or.inl h
          · by_cases hz : z = u
            · exact Or.inl hz
            · exact Or.inr ⟨h, hz, h'⟩
        · rintro (h | ⟨h, _, h'⟩)
          · exact ⟨Or.inl h, h ▸ hu⟩
          · exact ⟨Or.inr h, h'⟩
      have i2 : u ∉ Z ∩ D.erase u := fun h => huZ (mem_inter.1 h).1
      rw [erase_insert huZ, i1, card_insert_of_notMem i2, card_insert_of_notMem huZ]
      push_cast
      ring
    have hd : (0 : ℚ) < (G.degree v : ℚ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left s hd.le
    rw [mul_add, first, second, mul_div_cancel₀ _ hd.ne'] at this
    unfold hit; rw [hcard v]; exact this
  -- exchange the two endpoints, then Lemmas B and A at `u`
  have atu : ∀ u : V, ∑ v ∈ G.neighborFinset u, T v u ≤
      ((G.degree u : ℚ) + 1) * hit (univ.erase u) (R u) := by
    intro u
    have hA := planting_A (hR u) (nbr_subset G u)
    rw [G.card_neighborFinset_eq_degree] at hA
    refine le_trans (sum_le_sum fun v hv => ?_) hA
    have hvu : v ∈ univ.erase u := nbr_subset G u hv
    have huv : u ∈ G.neighborFinset v :=
      (G.mem_neighborFinset v u).2 ((G.mem_neighborFinset u v).1 hv).symm
    have hM : (G.neighborFinset v).erase u ⊆ (univ.erase u).erase v := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_erase.1 hz
      exact mem_erase.2 ⟨((G.mem_neighborFinset v z).1 h2).ne', mem_erase.2 ⟨h1, mem_univ _⟩⟩
    have hB := planting_B (hR u) hvu hM
    have hm : (#((G.neighborFinset v).erase u) : ℚ) + 2 = (G.degree v : ℚ) + 1 := by
      have : #((G.neighborFinset v).erase u) + 1 = G.degree v := by
        rw [card_erase_add_one huv, G.card_neighborFinset_eq_degree]
      have : (#((G.neighborFinset v).erase u) : ℚ) + 1 = G.degree v := by exact_mod_cast this
      linarith
    rw [hm, hcard u] at hB
    exact hB
  have swap : ∑ v, ∑ u ∈ G.neighborFinset v, T v u = ∑ u, ∑ v ∈ G.neighborFinset u, T v u := by
    apply sum_comm'
    intro v u
    simp [G.adj_comm]
  calc Q G (Plant G R) ≤ ∑ v : V, ((n : ℚ) + ∑ u ∈ G.neighborFinset v, T v u) :=
        sum_le_sum fun v _ => pick v
    _ = (n : ℚ) ^ 2 + ∑ u, ∑ v ∈ G.neighborFinset u, T v u := by
        rw [sum_add_distrib, swap, sum_const, card_univ, nsmul_eq_mul, sq]
    _ ≤ (n : ℚ) ^ 2 + Q G R := by
        have := sum_le_sum fun u (_ : u ∈ (univ : Finset V)) => atu u
        unfold Q; linarith
    _ = _ := by ring

end Graph

/-! ### Rooted trees -/

/-- Rooted trees with vertices labelled in `W`: a single vertex, or `graft a b`, obtained from
disjoint `a` and `b` by joining their roots by an edge and keeping the root of `a`. -/
inductive RTree (W : Type*) where
  | leaf : W → RTree W
  | graft : RTree W → RTree W → RTree W

namespace RTree
variable {W : Type*}

/-- Number of vertices. -/
def size : RTree W → ℕ
  | leaf _ => 1
  | graft a b => a.size + b.size

def root : RTree W → W
  | leaf x => x
  | graft a _ => a.root

noncomputable def labels : RTree W → Finset W
  | leaf x => {x}
  | graft a b => a.labels ∪ b.labels

noncomputable def edges : RTree W → Finset (Sym2 W)
  | leaf _ => ∅
  | graft a b => insert s(a.root, b.root) (a.edges ∪ b.edges)

/-- Labels are distinct. -/
def Good : RTree W → Prop
  | leaf _ => True
  | graft a b => a.Good ∧ b.Good ∧ Disjoint a.labels b.labels

/-- `Hosts G t v Y`: the rooted tree `t` embeds in `G` with root at `v` and all other vertices
in `Y` (for `v ∉ Y`). -/
def Hosts (G : SimpleGraph V) : RTree W → V → Finset V → Prop
  | leaf _ => fun _ _ => True
  | graft a b => fun v => Glue (Hosts G a v) (Plant G (Hosts G b) v)

lemma hosts_up (G : SimpleGraph V) (t : RTree W) (v : V) : Up (Hosts G t v) := by
  cases t with
  | leaf x => intro _ _ _ _; trivial
  | graft a b => exact Glue.up _ _

lemma root_mem (t : RTree W) : t.root ∈ t.labels := by
  induction t with
  | leaf x => simp [root, labels]
  | graft a b iha _ => exact mem_union_left _ iha

lemma mem_of_edge (t : RTree W) {x y : W} (h : s(x, y) ∈ t.edges) :
    x ∈ t.labels ∧ y ∈ t.labels := by
  induction t with
  | leaf z => simp [edges] at h
  | graft a b iha ihb =>
    simp only [edges, mem_insert, mem_union] at h
    simp only [labels, mem_union]
    rcases h with h | h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl a.root_mem, Or.inr b.root_mem⟩
      · exact ⟨Or.inr b.root_mem, Or.inl a.root_mem⟩
    · exact ⟨Or.inl (iha h).1, Or.inl (iha h).2⟩
    · exact ⟨Or.inr (ihb h).1, Or.inr (ihb h).2⟩

lemma size_eq {t : RTree W} (h : t.Good) : t.size = #t.labels := by
  induction t with
  | leaf x => simp [size, labels]
  | graft a b iha ihb =>
    simp only [size, labels, card_union_of_disjoint h.2.2, iha h.1, ihb h.2.1]

/-- A hosted tree is really embedded. -/
lemma Hosts.embed {G : SimpleGraph V} {t : RTree W} (ht : t.Good) {v : V} {Y : Finset V}
    (hv : v ∉ Y) (h : Hosts G t v Y) :
    ∃ φ : W → V, φ t.root = v ∧ Set.InjOn φ t.labels ∧ (∀ x ∈ t.labels, φ x ∈ insert v Y) ∧
      ∀ x y, s(x, y) ∈ t.edges → G.Adj (φ x) (φ y) := by
  induction t generalizing v Y with
  | leaf x =>
    refine ⟨fun _ => v, rfl, ?_, ?_, ?_⟩
    · intro a ha b hb _
      simp only [labels, coe_singleton, Set.mem_singleton_iff] at ha hb
      rw [ha, hb]
    · intro _ _; exact mem_insert_self _ _
    · intro a b hab; simp [edges] at hab
  | graft a b iha ihb =>
    obtain ⟨Y₁, Y₂, hd, hs, h1, u, hu, hadj, h2⟩ := h
    have hv1 : v ∉ Y₁ := fun h => hv (hs (mem_union_left _ h))
    have hv2 : v ∉ Y₂ := fun h => hv (hs (mem_union_right _ h))
    obtain ⟨f, f1, f2, f3, f4⟩ := iha ht.1 hv1 h1
    obtain ⟨g, g1, g2, g3, g4⟩ := ihb ht.2.1 (notMem_erase u Y₂) h2
    rw [insert_erase hu] at g3
    have hnot : ∀ x ∈ b.labels, x ∉ a.labels := fun x hx hx' =>
      disjoint_left.1 ht.2.2 hx' hx
    have fg : ∀ x ∈ a.labels, ∀ y ∈ b.labels, f x ≠ g y := by
      intro x hx y hy e
      have hy' := g3 y hy
      rcases mem_insert.1 (f3 x hx) with h | h
      · exact hv2 (h ▸ e ▸ hy')
      · exact disjoint_left.1 hd h (e ▸ hy')
    refine ⟨fun x => if x ∈ a.labels then f x else g x, ?_, ?_, ?_, ?_⟩
    · simp only [root, a.root_mem, ite_true, f1]
    · intro x hx y hy hxy
      simp only [labels, coe_union, Set.mem_union, mem_coe] at hx hy
      by_cases xa : x ∈ a.labels <;> by_cases ya : y ∈ a.labels <;>
        simp only [xa, ya, ite_true, ite_false] at hxy
      · exact f2 xa ya hxy
      · exact absurd hxy (fg x xa y (hy.resolve_left ya))
      · exact absurd hxy.symm (fg y ya x (hx.resolve_left xa))
      · exact g2 (hx.resolve_left xa) (hy.resolve_left ya) hxy
    · intro x hx
      simp only [labels, mem_union] at hx
      by_cases xa : x ∈ a.labels
      · simp only [xa, ite_true]
        rcases mem_insert.1 (f3 x xa) with h | h
        · exact mem_insert.2 (Or.inl h)
        · exact mem_insert_of_mem (hs (mem_union_left _ h))
      · simp only [xa, ite_false]
        exact mem_insert_of_mem (hs (mem_union_right _ (g3 x (hx.resolve_left xa))))
    · intro x y hxy
      simp only [edges, mem_insert, mem_union] at hxy
      have ra := a.root_mem
      have rb := hnot _ b.root_mem
      rcases hxy with h | h | h
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [ra, rb, ite_true, ite_false, f1, g1]; exact hadj
        · simp only [ra, rb, ite_true, ite_false, f1, g1]; exact hadj.symm
      · obtain ⟨p, q⟩ := a.mem_of_edge h
        simp only [p, q, ite_true]; exact f4 x y h
      · obtain ⟨p, q⟩ := b.mem_of_edge h
        simp only [hnot x p, hnot y q, ite_false]; exact g4 x y h

/-- Attach a new vertex `z` below `p`. -/
lemma exists_attach {t : RTree W} (ht : t.Good) {p z : W} (hp : p ∈ t.labels)
    (hz : z ∉ t.labels) : ∃ t' : RTree W, t'.Good ∧ t'.root = t.root ∧
      t'.labels = insert z t.labels ∧ t'.edges = insert s(p, z) t.edges := by
  induction t with
  | leaf x =>
    simp only [labels, mem_singleton] at hp hz
    subst hp
    refine ⟨graft (leaf p) (leaf z), ⟨trivial, trivial, ?_⟩, rfl, ?_, ?_⟩
    · simpa [labels] using fun h : p = z => hz h.symm
    · ext y; simp only [labels, mem_union, mem_singleton, mem_insert]; tauto
    · simp [edges, root]
  | graft a b iha ihb =>
    simp only [labels, mem_union, not_or] at hp hz
    by_cases ha : p ∈ a.labels
    · obtain ⟨a', h1, h2, h3, h4⟩ := iha ht.1 ha hz.1
      refine ⟨graft a' b, ⟨h1, ht.2.1, ?_⟩, h2, ?_, ?_⟩
      · rw [h3]; exact disjoint_insert_left.2 ⟨hz.2, ht.2.2⟩
      · simp only [labels, h3, insert_union]
      · simp only [edges, h2, h4, insert_union]; exact insert_comm _ _ _
    · obtain ⟨b', h1, h2, h3, h4⟩ := ihb ht.2.1 (hp.resolve_left ha) hz.2
      refine ⟨graft a b', ⟨ht.1, h1, ?_⟩, rfl, ?_, ?_⟩
      · rw [h3]; exact disjoint_insert_right.2 ⟨hz.1, ht.2.2⟩
      · simp only [labels, h3, union_insert]
      · simp only [edges, h2, h4, union_insert]; exact insert_comm _ _ _

/-- Every finite tree, rooted at any vertex `r`, is the underlying graph of some `RTree`. -/
lemma exists_of_isTree [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    ∃ t : RTree W, t.root = r ∧ t.Good ∧ t.size = Fintype.card W ∧ t.labels = univ ∧
      t.edges = T.edgeFinset := by
  have grow : ∀ j, j + 1 ≤ Fintype.card W → ∃ t : RTree W, t.root = r ∧ t.Good ∧ #t.labels = j + 1 ∧
      #t.edges = j ∧ t.edges ⊆ T.edgeFinset := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨leaf r, rfl, trivial, by simp [labels], by simp [edges], by simp [edges]⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, h0, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨y, hy⟩ : ∃ y, y ∉ t.labels := by
        by_contra hcon
        push Not at hcon
        have : t.labels = univ := eq_univ_iff_forall.2 hcon
        rw [this, card_univ] at h2; omega
      obtain ⟨p⟩ := hT.connected.preconnected t.root y
      obtain ⟨d, _, hd1, hd2⟩ :=
        p.exists_boundary_dart (t.labels : Set W) (by exact_mod_cast t.root_mem)
          (by exact_mod_cast hy)
      have hd1' : d.fst ∈ t.labels := by exact_mod_cast hd1
      have hd2' : d.snd ∉ t.labels := by exact_mod_cast hd2
      obtain ⟨t', g1, g2, g3, g4⟩ := exists_attach h1 hd1' hd2'
      refine ⟨t', g2.trans h0, g1, ?_, ?_, ?_⟩
      · rw [g3, card_insert_of_notMem hd2', h2]
      · rw [g4, card_insert_of_notMem fun h => hd2' (t.mem_of_edge h).2, h3]
      · rw [g4]
        refine insert_subset ?_ h4
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact d.adj
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.2 hT.connected.nonempty
  obtain ⟨t, h0, h1, h2, h3, h4⟩ := grow (Fintype.card W - 1) (by omega)
  have hE := hT.card_edgeFinset
  have hL : #t.labels = Fintype.card W := by omega
  exact ⟨t, h0, h1, by rw [size_eq h1, hL], (card_eq_iff_eq_univ _).1 hL,
    eq_of_subset_of_card_le h4 (by omega)⟩

end RTree

/-! ### Main results -/

section Main
variable [Fintype V] {W : Type*}

/-- **Claim W** (weighted failure bound). For every finite graph `G` on `n` vertices and every
rooted tree `t`, `∑ᵥ (d(v) + 1) · E[hitting time of t at v] ≤ (|t| - 1) · n²`; dividing by `n`,
`∑ᵥ (d(v) + 1) · P(v fails t) ≤ (|t| - 1) · n`. -/
theorem weighted_failure_bound (G : SimpleGraph V) (t : RTree W) :
    ∑ v, ((G.degree v : ℚ) + 1) * hit (univ.erase v) (t.Hosts G v) ≤
      ((t.size : ℚ) - 1) * (Fintype.card V : ℚ) ^ 2 := by
  induction t with
  | leaf x => simp [RTree.Hosts, RTree.size, hit, ind]
  | graft a b iha ihb =>
    have hP := Q_plant G (R := b.Hosts G) (b.hosts_up G)
    have hG : ∑ v, ((G.degree v : ℚ) + 1) * hit (univ.erase v) ((a.graft b).Hosts G v) ≤
        ∑ v, (((G.degree v : ℚ) + 1) * hit (univ.erase v) (a.Hosts G v) +
          ((G.degree v : ℚ) + 1) * hit (univ.erase v) (Plant G (b.Hosts G) v)) := by
      refine sum_le_sum fun v _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hit_glue _ _ _) (by positivity)
    rw [sum_add_distrib] at hG
    unfold Q at hP
    simp only [RTree.size]
    push_cast
    linarith

/-- `T` embeds in `G` with `z ↦ v` and all other vertices in `Y`. -/
def EmbedsAt (G : SimpleGraph V) (T : SimpleGraph W) (z : W) (v : V) (Y : Finset V) : Prop :=
  ∃ φ : W → V, Function.Injective φ ∧ φ z = v ∧ (∀ x, φ x ∈ insert v Y) ∧
    ∀ x y, T.Adj x y → G.Adj (φ x) (φ y)

omit [Fintype V] in
lemma EmbedsAt.of_hosts [Fintype W] {G : SimpleGraph V} {T : SimpleGraph W} {t : RTree W}
    (h1 : t.Good) (h3 : t.labels = univ) (h4 : t.edges = T.edgeFinset) {v : V} {Y : Finset V}
    (hv : v ∉ Y) (h : t.Hosts G v Y) : EmbedsAt G T t.root v Y := by
  obtain ⟨φ, f1, f2, f3, f4⟩ := RTree.Hosts.embed h1 hv h
  refine ⟨φ, fun x y e => f2 (by simp [h3]) (by simp [h3]) e, f1,
    fun x => f3 x (by simp [h3]), fun x y hxy => f4 x y ?_⟩
  rw [h4, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact hxy

/-- **Claim W for ordinary trees**: every finite tree `T`, every root `z`, genuine embeddings. -/
theorem weighted_failure_bound_tree [Fintype W] (G : SimpleGraph V) {T : SimpleGraph W}
    (hT : T.IsTree) (z : W) :
    ∑ v, ((G.degree v : ℚ) + 1) * hit (univ.erase v) (EmbedsAt G T z v) ≤
      ((Fintype.card W : ℚ) - 1) * (Fintype.card V : ℚ) ^ 2 := by
  obtain ⟨t, rfl, h1, h2, h3, h4⟩ := RTree.exists_of_isTree hT z
  rw [← h2]
  refine le_trans (sum_le_sum fun v _ => ?_) (weighted_failure_bound G t)
  refine mul_le_mul_of_nonneg_left (hit_anti fun Y hY h => ?_) (by positivity)
  exact EmbedsAt.of_hosts h1 h3 h4 (fun h' => notMem_erase v univ (hY h')) h

omit [Fintype V] in
lemma EmbedsAt.up (G : SimpleGraph V) (T : SimpleGraph W) (z : W) (v : V) :
    Up (EmbedsAt G T z v) := by
  rintro Y Z hYZ ⟨φ, h1, h2, h3, h4⟩
  exact ⟨φ, h1, h2, fun x => insert_subset_insert v hYZ (h3 x), h4⟩

/-- Claim W implies the jumping-edge bound of Riordan–Scott (Theorem 7 of arXiv:2609.15893):
`del (univ.erase v) P u / n` is the probability that, in a uniformly random ordering of
`V \ {v}`, the vertices before `u` do not yet host `T` at `v`. -/
theorem non_jumping_bound [Fintype W] (G : SimpleGraph V) {T : SimpleGraph W}
    (hT : T.IsTree) (z : W) :
    ∑ v, ∑ u ∈ G.neighborFinset v, del (univ.erase v) (EmbedsAt G T z v) u ≤
      ((Fintype.card W : ℚ) - 1) * (Fintype.card V : ℚ) ^ 2 := by
  refine le_trans (sum_le_sum fun v _ => ?_) (weighted_failure_bound_tree G hT z)
  have h := planting_A (EmbedsAt.up G T z v) (nbr_subset G v)
  rwa [G.card_neighborFinset_eq_degree] at h

/-- **Erdős–Sós theorem.** A graph on `n` vertices with more than `(k - 2) n / 2` edges contains
every tree on `k` vertices. -/
theorem erdos_sos [Fintype W] (G : SimpleGraph V) [Fintype G.edgeSet] {T : SimpleGraph W}
    (hT : T.IsTree)
    (hG : ((Fintype.card W : ℚ) - 2) * Fintype.card V < 2 * #G.edgeFinset) :
    T.IsContained G := by
  by_contra hcon
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨t, _, h1, h2, h3, h4⟩ := RTree.exists_of_isTree hT r
  have hno : ∀ v : V, ∀ Y ⊆ univ.erase v, ¬ t.Hosts G v Y := by
    intro v Y hY h
    have hv : v ∉ Y := fun h' => notMem_erase v univ (hY h')
    obtain ⟨φ, _, f2, _, f4⟩ := RTree.Hosts.embed h1 hv h
    refine hcon ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
    · intro x y hxy
      apply f4
      rw [h4, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hxy
    · intro x y hxy
      exact f2 (by simp [h3]) (by simp [h3]) hxy
  have hhit : ∀ v : V, hit (univ.erase v) (t.Hosts G v) = Fintype.card V := by
    intro v
    have h := hit_inter (univ.erase v) (∅ : Finset V) (empty_subset _)
    have hc : (#(univ.erase v) : ℚ) + 1 = Fintype.card V := by
      exact_mod_cast (card_erase_add_one (mem_univ v)).trans card_univ
    rw [hc] at h
    simp only [card_empty, Nat.cast_zero, zero_add, div_one] at h
    rw [← h]
    refine sum_congr rfl fun Y hY => ?_
    have := hno v Y (mem_powerset.1 hY)
    simp [ind, this]
  have hW := weighted_failure_bound G t
  simp only [hhit] at hW
  rw [← sum_mul, sum_add_distrib, h2] at hW
  have hdeg : ∑ v, (G.degree v : ℚ) = 2 * #G.edgeFinset := by
    have := G.sum_degrees_eq_twice_card_edges
    have h' : (∑ v, (G.degree v : ℚ)) = ((∑ v, G.degree v : ℕ) : ℚ) := by push_cast; rfl
    rw [h', this]
    push_cast
    congr!
  rw [hdeg, sum_const, card_univ, nsmul_eq_mul, mul_one] at hW
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
    rw [h0] at hG
    have : (∑ v, (G.degree v : ℚ)) = 0 := by simp
    rw [hdeg] at this
    simp only [Nat.cast_zero, mul_zero] at hG
    linarith
  · have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast hpos
    have : (2 * (#G.edgeFinset : ℚ) + Fintype.card V) ≤
        ((Fintype.card W : ℚ) - 1) * Fintype.card V := by
      apply le_of_mul_le_mul_right _ hn
      linarith
    linarith

/-- Average-degree form, for trees with `k` **edges**: average degree `> k - 1` suffices. -/
theorem erdos_sos_averageDegree [Nonempty V] [Fintype W] (G : SimpleGraph V)
    [Fintype G.edgeSet] {T : SimpleGraph W} (hT : T.IsTree) {k : ℕ}
    (hk : Fintype.card W = k + 1)
    (hG : (k : ℚ) - 1 < (∑ v, (G.degree v : ℚ)) / Fintype.card V) :
    T.IsContained G := by
  apply erdos_sos G hT
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [lt_div_iff₀ hn] at hG
  have hdeg : ∑ v, (G.degree v : ℚ) = 2 * #G.edgeFinset := by
    have := G.sum_degrees_eq_twice_card_edges
    have h' : (∑ v, (G.degree v : ℚ)) = ((∑ v, G.degree v : ℕ) : ℚ) := by push_cast; rfl
    rw [h', this]
    push_cast
    congr!
  rw [hdeg] at hG
  rw [hk]; push_cast
  linarith

end Main

end ErdosSos

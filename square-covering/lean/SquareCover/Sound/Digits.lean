import SquareCover.Lines.Check
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals

/-! Lemmas 4 and 5 (Section S): arithmetic with 48-bit digits. -/

namespace SquareCover.Sound

/-- The `i`-th 48-bit digit. -/
def dig (X i : ℕ) : ℕ := X / 2 ^ (48 * i) % 2 ^ 48

/-- **Lemma 4 (a).** -/
theorem lemma4a (X m i : ℕ) : dig (X >>> (48 * m)) i = dig X (i + m) := by
  rw [dig, dig, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 48 * m + 48 * i = 48 * (i + m) by ring]

theorem mod_succ (X i : ℕ) : X % 2 ^ (48 * (i + 1)) = X % 2 ^ (48 * i) + 2 ^ (48 * i) * dig X i := by
  rw [show 48 * (i + 1) = 48 * i + 48 by ring, pow_add, Nat.mod_mul, dig]

/-- No carries: the sum of the low parts is the low part of the sum. -/
theorem low_add_mul (X Y r : ℕ) (h : ∀ i, dig X i + r * dig Y i < 2 ^ 48) (i : ℕ) :
    X % 2 ^ (48 * i) + r * (Y % 2 ^ (48 * i)) < 2 ^ (48 * i) := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [mod_succ, mod_succ, show 48 * (i + 1) = 48 * i + 48 by ring, pow_add]
    have := Nat.mul_le_mul_left (2 ^ (48 * i)) (Nat.succ_le_of_lt (h i))
    nlinarith

/-- **Lemma 4 (b).** -/
theorem lemma4b (X Y r : ℕ) (h : ∀ i, dig X i + r * dig Y i < 2 ^ 48) (i : ℕ) :
    dig (X + r * Y) i = dig X i + r * dig Y i := by
  have hl := low_add_mul X Y r h i
  have hP : 0 < 2 ^ (48 * i) := by positivity
  have e : X + r * Y = (X % 2 ^ (48 * i) + r * (Y % 2 ^ (48 * i))) + 2 ^ (48 * i) * (X / 2 ^ (48 * i) + r * (Y / 2 ^ (48 * i))) := by
    conv_lhs => rw [← Nat.mod_add_div X (2 ^ (48 * i)), ← Nat.mod_add_div Y (2 ^ (48 * i))]
    ring
  have q : (X + r * Y) / 2 ^ (48 * i) = X / 2 ^ (48 * i) + r * (Y / 2 ^ (48 * i)) := by
    rw [e, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hl, zero_add]
  have hd := h i
  rw [dig, q]
  have k := h i
  unfold dig at k ⊢
  have e1 := Nat.mod_add_div (X / 2 ^ (48 * i)) (2 ^ 48)
  have e2 := Nat.mod_add_div (Y / 2 ^ (48 * i)) (2 ^ 48)
  have e3 : X / 2 ^ (48 * i) + r * (Y / 2 ^ (48 * i)) = (X / 2 ^ (48 * i) % 2 ^ 48 + r * (Y / 2 ^ (48 * i) % 2 ^ 48)) +
      2 ^ 48 * (X / 2 ^ (48 * i) / 2 ^ 48 + r * (Y / 2 ^ (48 * i) / 2 ^ 48)) := by
    conv_lhs => rw [← e1, ← e2]
    ring
  rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k]

theorem ext_dig {X Y : ℕ} (h : ∀ i, dig X i = dig Y i) : X = Y := by
  have key : ∀ i, X % 2 ^ (48 * i) = Y % 2 ^ (48 * i) := by
    intro i
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih => rw [mod_succ, mod_succ, ih, h i]
  have hb : ∀ Z : ℕ, Z < 2 ^ (48 * (Z + 1)) := fun Z =>
    (Nat.lt_two_pow_self (n := Z)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 : X < 2 ^ (48 * (X + Y + 1)) := (hb X).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : Y < 2 ^ (48 * (X + Y + 1)) := (hb Y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := key (X + Y + 1)
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this

theorem dig_land (X Y i : ℕ) : dig (X &&& Y) i = dig X i &&& dig Y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [dig, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_div_two_pow]
  by_cases h : j < 48 <;> simp [h]

theorem land_guard {a : ℕ} (h : a < 2 ^ 48) : a &&& 2 ^ 47 = 2 ^ 47 ↔ 2 ^ 47 ≤ a := by
  constructor
  · intro e; rw [← e]; exact Nat.and_le_left
  · intro g
    have tb : a.testBit 47 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have : a / 2 ^ 47 = 1 := by omega
      rw [this]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases e : 47 = j
    · subst e; simp [tb]
    · simp [e]

theorem le_of_dig {P M : ℕ} (h : ∀ i, dig P i ≤ dig M i) : P ≤ M := by
  have key : ∀ i, P % 2 ^ (48 * i) ≤ M % 2 ^ (48 * i) := by
    intro i
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih => rw [mod_succ, mod_succ]; exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h i))
  have h1 : P < 2 ^ (48 * (P + 1)) := (Nat.lt_two_pow_self (n := P)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := key (P + 1)
  rw [Nat.mod_eq_of_lt h1] at this
  exact this.trans (Nat.mod_le _ _)

theorem dig_sub {P M : ℕ} (h : ∀ i, dig P i ≤ dig M i) (i : ℕ) : dig (M - P) i = dig M i - dig P i := by
  have e : ∀ j, dig (M - P) j = dig M j - dig P j := by
    have hz : ∀ j, dig P j + 1 * dig (M - P) j < 2 ^ 48 ∨ True := fun _ => .inr trivial
    intro j
    have hlow : P % 2 ^ (48 * j) ≤ M % 2 ^ (48 * j) := by
      induction j with
      | zero => simp [Nat.mod_one]
      | succ j ih => rw [mod_succ, mod_succ]; exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h j))
    have hB : 0 < 2 ^ (48 * j) := by positivity
    have hdiv : P / 2 ^ (48 * j) ≤ M / 2 ^ (48 * j) := Nat.div_le_div_right (le_of_dig h)
    have eP := Nat.mod_add_div P (2 ^ (48 * j))
    have eM := Nat.mod_add_div M (2 ^ (48 * j))
    have q : (M - P) / 2 ^ (48 * j) = M / 2 ^ (48 * j) - P / 2 ^ (48 * j) := by
      have : M - P = (M % 2 ^ (48 * j) - P % 2 ^ (48 * j)) + 2 ^ (48 * j) * (M / 2 ^ (48 * j) - P / 2 ^ (48 * j)) := by
        rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left (2 ^ (48 * j)) hdiv
        omega
      rw [this, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ((Nat.sub_le _ _).trans_lt (Nat.mod_lt _ hB)), zero_add]
    have hj := h j
    unfold dig at hj ⊢
    rw [q]
    omega
  exact e i

/-- **Lemma 4 (c).** The packed comparison `P ≤ lim + N`, digit by digit. -/
theorem lemma4c {L G P N n : ℕ} {lim : ℕ → ℕ} (hG : ∀ i, dig G i = if i < n then 2 ^ 47 else 0)
    (hL : ∀ i, dig L i = if i < n then 2 ^ 47 + lim i else 0) (hlim : ∀ i, lim i ≤ 2 ^ 46)
    (hP : ∀ i, dig P i ≤ 2 ^ 45) (hN : ∀ i, dig N i ≤ 2 ^ 45) (hP0 : ∀ i, n ≤ i → dig P i = 0) :
    Nat.beq (Nat.land (L + N - P) G) G = true ↔ ∀ i < n, dig P i ≤ lim i + dig N i := by
  have hLN : ∀ i, dig (L + N) i = dig L i + dig N i := by
    intro i
    have := lemma4b L N 1 (fun i => by
      have h1 := hL i; have h2 := hN i; have h3 := hlim i
      split_ifs at h1 <;> omega) i
    simpa using this
  have hle : ∀ i, dig P i ≤ dig (L + N) i := by
    intro i
    rw [hLN, hL]
    have := hP i
    split_ifs with c
    · omega
    · rw [hP0 i (not_lt.1 c)]; exact Nat.zero_le _
  have hA : ∀ i, dig (L + N - P) i = dig L i + dig N i - dig P i := fun i => by rw [dig_sub hle, hLN]
  constructor
  · intro e0 i hi
    have e : Nat.land (L + N - P) G = G := Nat.eq_of_beq_eq_true e0
    have h1 : dig (L + N - P) i &&& 2 ^ 47 = 2 ^ 47 := by
      have := congrArg (fun X => dig X i) e
      rw [show Nat.land (L + N - P) G = (L + N - P) &&& G from rfl] at this
      beta_reduce at this
      rwa [dig_land, hG, if_pos hi] at this
    have h2 : dig (L + N - P) i < 2 ^ 48 := Nat.mod_lt _ (by norm_num)
    have h3 := (land_guard h2).1 h1
    rw [hA, hL, if_pos hi] at h3
    have := hP i
    omega
  · intro h
    have e : Nat.land (L + N - P) G = G := by
      apply ext_dig
      intro i
      rw [show Nat.land (L + N - P) G = (L + N - P) &&& G from rfl, dig_land, hG]
      split_ifs with c
      · have h2 : dig (L + N - P) i < 2 ^ 48 := Nat.mod_lt _ (by norm_num)
        refine (land_guard h2).2 ?_
        rw [hA, hL, if_pos c]
        have := h i c
        omega
      · simp
    rw [e]
    exact Nat.beq_refl G

/-! ### Lemma 5 -/

/-- Mass of a line below `z` (units: density times `2^-24`), `z = j Q + ρ`. -/
def cum (V : ℕ → ℕ) (z : ℕ) : ℕ := (∑ j ∈ Finset.range (z / 4194304), V j) * 4194304 + V (z / 4194304) * (z % 4194304)

theorem force_eq {α : Type*} (n : ℕ) (f : ℕ → α) : Lines.force n f = f n := by cases n <;> rfl

/-- **Lemma 5.** One digit of `below`. `m` is the digit of the translate, `C` and `W` the packed tables. -/
theorem lemma5 (C W mi mj i z m : ℕ) (h : ∀ j, dig C j + (z % 4194304) * dig W j < 2 ^ 48) :
    dig (Lines.below C W mi mj i z) m =
      dig C (m + (i * mi + (z / 4194304 - 12) * mj)) + (z % 4194304) * dig W (m + (i * mi + (z / 4194304 - 12) * mj)) := by
  rw [Lines.below, force_eq, mul_comm (W >>> _), lemma4b]
  · rw [lemma4a, lemma4a]
  · intro j; rw [lemma4a, lemma4a]; exact h _

end SquareCover.Sound

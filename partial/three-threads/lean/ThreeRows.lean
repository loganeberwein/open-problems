/-
Theorem 3.5 (three-threads.pdf): the natural-descent polynomial of a shape with at most three rows
has only real zeros. The algebra of the main case is in `ThreeRow.lean`.
-/
import Shapes
import ThreeRow
import Mathlib.Analysis.Real.Sqrt

open Polynomial Finset

namespace NaturalDescents

open BoxProof (base Adm Dom)

theorem Gdet_three (l : Fin 3 → ℕ) (m : ℕ) : Gdet l m = ThreeRow.G (l 0) (l 1) (l 2) m := by
  unfold Gdet ThreeRow.G
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  generalize l 0 = a
  generalize l 1 = b
  generalize l 2 = c
  have h1 : c + 0 + 1 - 2 = c - 1 := by omega
  have h2 : c + 1 + 1 - 2 = c := by omega
  have h3 : b + 0 + 1 - 1 = b := by omega
  have h4 : b + 1 + 1 - 1 = b + 1 := by omega
  have h5 : b + 2 + 1 - 1 = b + 2 := by omega
  rcases m with _ | m <;> rcases c with _ | c <;>
    simp [h3, h4, h5, Nat.descFactorial_succ, Nat.ascFactorial_succ] <;> ring

/-- the determinant formula for three rows with all factorials cleared -/
theorem omega_three (l : Fin 3 → ℕ) (m : ℕ) :
    (omega l m : ℝ) * (((l 0 + 2).factorial * (l 1 + 1).factorial * (l 2).factorial : ℕ) : ℝ) *
        (((m.factorial : ℝ)) * ((m+1).factorial : ℝ) * ((m+2).factorial : ℝ))
      = ((l 0 + m).factorial : ℝ) * ((l 1 + m).factorial : ℝ) * ((l 2 + m).factorial : ℝ) *
        (ThreeRow.G (l 0) (l 1) (l 2) m : ℝ) := by
  have h := omega_factor l m
  rw [Gdet_three] at h
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at h
  rw [show l 0 + 3 - 1 - 0 = l 0 + 2 by omega, show l 1 + 3 - 1 - 1 = l 1 + 1 by omega,
    show l 2 + 3 - 1 - 2 = l 2 by omega, Nat.add_zero] at h
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at h' ⊢
  linear_combination h'

private theorem fne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero

/-- the factorials `(a+m)!` through the multisets -/
theorem seg1 (b m : ℕ) : ((b + m).factorial : ℝ) = fval (seg 1 b) m * (m.factorial : ℝ) := by
  have := fval_seg 1 b m le_rfl (by omega)
  rw [show m + 1 - 1 = m by omega] at this
  rw [this, Nat.add_comm]

theorem seg2 (b m : ℕ) (h : 1 ≤ b) :
    ((b + m).factorial : ℝ) = fval (seg 2 b) m * ((m+1).factorial : ℝ) := by
  have := fval_seg 2 b m (by omega) (by omega)
  rw [show m + 2 - 1 = m + 1 by omega] at this
  rw [this, Nat.add_comm]

theorem seg3 (b m : ℕ) (h : 2 ≤ b) :
    ((b + m).factorial : ℝ) = fval (seg 3 b) m * ((m+2).factorial : ℝ) := by
  have := fval_seg 3 b m (by omega) (by omega)
  rw [show m + 3 - 1 = m + 2 by omega] at this
  rw [this, Nat.add_comm]

variable {l : Fin 3 → ℕ} {P : ℤ[X]}

/-- one row -/
theorem three_one (a : ℕ) (h0 : l 0 = a) (h1 : l 1 = 0) (h2 : l 2 = 0)
    (hP : IsNumerator a (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  refine splits_single hP a 0 (1 / (a.factorial : ℝ)) (by simp)
    (by simp [BoxProof.card_base]) fun m => ?_
  have h := omega_three l m
  have hG : ThreeRow.G a 0 0 m = ((a:ℤ)+1) * ((a:ℤ)+2) * (((m:ℤ)+1) * ((m:ℤ)+1) * ((m:ℤ)+2)) := by
    unfold ThreeRow.G; ring
  rw [h0, h1, h2, Nat.cast_zero, hG] at h
  have e1 : (((m+1).factorial : ℕ) : ℝ) = ((m:ℝ)+1) * m.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have e2 : (((m+2).factorial : ℕ) : ℝ) = ((m:ℝ)+2) * (((m:ℝ)+1) * m.factorial) := by
    rw [Nat.factorial_succ]; push_cast [e1]; ring
  have e3 : (((a+2).factorial : ℕ) : ℝ) = ((a:ℝ)+2) * (((a:ℝ)+1) * a.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [add_zero, base_eq_seg]
  have hf := seg1 a m
  rw [Nat.zero_add] at h
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, mul_one, e1, e2, e3, hf] at h
  push_cast at h
  have key : (((a:ℝ)+2) * (((a:ℝ)+1)) * (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+2)) *
      (m.factorial : ℝ)^3) * ((omega l m : ℝ) * a.factorial - fval (seg 1 a) m) = 0 := by
    linear_combination h
  have hne : (((a:ℝ)+2) * (((a:ℝ)+1)) * (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+2)) *
      (m.factorial : ℝ)^3) ≠ 0 := by
    have := fne m
    positivity
  have := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)
  rw [← this]
  field_simp

private theorem fac1 (m : ℕ) : (((m+1).factorial : ℕ) : ℝ) = ((m:ℝ)+1) * m.factorial := by
  rw [Nat.factorial_succ]; push_cast; ring

private theorem fac2 (m : ℕ) :
    (((m+2).factorial : ℕ) : ℝ) = ((m:ℝ)+2) * (((m:ℝ)+1) * m.factorial) := by
  rw [Nat.factorial_succ]; push_cast [fac1]; ring

/-- two rows -/
theorem three_two (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) (h0 : l 0 = a) (h1 : l 1 = b) (h2 : l 2 = 0)
    (hP : IsNumerator (a + b) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  have hab' : (b:ℝ) ≤ a := by exact_mod_cast hab
  have hd : (0:ℝ) < a + 1 - b := by linarith
  set r : ℝ := ((a:ℝ)+1) / (a + 1 - b) with hr
  have hr0 : 0 ≤ r := div_nonneg (by positivity) hd.le
  have hr1 : r ≤ (a:ℝ) + 1 := by
    rw [hr, div_le_iff₀ hd]
    have h1 : (1:ℝ) ≤ a + 1 - b := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  refine splits_single hP a (seg 2 b + {r}) ((a + 1 - b) / ((a+1).factorial * b.factorial))
    (fun x hx => ?_) ?_ fun m => ?_
  · rcases Multiset.mem_add.1 hx with hx | hx
    · have h := mem_seg hx
      have : (2:ℝ) ≤ x := by exact_mod_cast h.1
      exact ⟨by linarith, by linarith [h.2]⟩
    · rw [Multiset.mem_singleton.1 hx]; exact ⟨hr0, hr1⟩
  · simp only [Multiset.card_add, BoxProof.card_base, card_seg, Multiset.card_singleton]
    omega
  have h := omega_three l m
  have hG : (ThreeRow.G a b 0 m : ℝ) = ((m:ℝ)+1) * ((m:ℝ)+2) * ((a:ℝ)+2) * ((b:ℝ)+1) *
      (((a:ℝ)+1-b) * m + (a+1)) := by
    have : ThreeRow.G a b 0 m = ((m:ℤ)+1) * ((m:ℤ)+2) * ((a:ℤ)+2) * ((b:ℤ)+1) *
        (((a:ℤ)+1-b) * m + (a+1)) := by
      unfold ThreeRow.G; ring
    rw [this]; push_cast; ring
  rw [h0, h1, h2] at h
  rw [Nat.cast_zero, hG] at h
  have e3 : (((a+2).factorial : ℕ) : ℝ) = ((a:ℝ)+2) * ((a+1).factorial : ℝ) := by
    rw [Nat.factorial_succ (a+1)]; push_cast; ring
  have e4 : (((b+1).factorial : ℕ) : ℝ) = ((b:ℝ)+1) * (b.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfa := seg1 a m
  have hfb := seg2 b m hb
  rw [Nat.zero_add] at h
  push_cast only [Nat.cast_mul] at h
  rw [e3, e4, hfa, hfb, fac2 m, fac1 m] at h
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at h
  have hr' : ((a:ℝ)+1-b) * m + (a+1) = (a+1-b) * (m + r) := by
    rw [hr, mul_add, mul_div_cancel₀ _ hd.ne']
  rw [hr'] at h
  rw [fval_add, fval_add, base_eq_seg, show fval {r} m = (m:ℝ) + r by simp [fval]]
  have key : (((a:ℝ)+2) * ((b:ℝ)+1) * (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+2)) * (m.factorial : ℝ)^3) *
      ((omega l m : ℝ) * ((a+1).factorial * b.factorial)
        - (a+1-b) * (fval (seg 1 a) m * (fval (seg 2 b) m * (m + r)))) = 0 := by
    linear_combination h
  have hne : (((a:ℝ)+2) * ((b:ℝ)+1) * (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+2)) *
      (m.factorial : ℝ)^3) ≠ 0 := by
    have := fne m
    positivity
  have := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)
  have hK : (((a+1).factorial : ℝ) * (b.factorial : ℝ)) ≠ 0 := mul_ne_zero (fne _) (fne _)
  rw [div_mul_eq_mul_div, eq_div_iff hK]
  exact this

/-- shapes `(a, 1, 1)` -/
theorem three_hook (a : ℕ) (ha : 1 ≤ a) (h0 : l 0 = a) (h1 : l 1 = 1) (h2 : l 2 = 1)
    (hP : IsNumerator (a + 2) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  -- the identity `2 (a+2)! Ω = f_[1,a] g`
  have main : ∀ m : ℕ, (omega l m : ℝ) * (2 * ((a+2).factorial : ℝ)) = fval (seg 1 a) m *
      ((a:ℝ)*(a+1)*m^2 + a*(3*a+7)*m + 2*(a+1)*(a+2)) := by
    intro m
    have h := omega_three l m
    have hG : (ThreeRow.G a 1 1 m : ℝ) = ((m:ℝ)+2) *
        ((a:ℝ)*(a+1)*m^2 + a*(3*a+7)*m + 2*(a+1)*(a+2)) := by
      have : ThreeRow.G a 1 1 m = ((m:ℤ)+2) *
          ((a:ℤ)*(a+1)*m^2 + a*(3*a+7)*m + 2*(a+1)*(a+2)) := by
        unfold ThreeRow.G; ring
      rw [this]; push_cast; ring
    rw [h0, h1, h2] at h
    rw [Nat.cast_one, hG] at h
    have hfa := seg1 a m
    push_cast only [Nat.cast_mul] at h
    rw [hfa, show 1 + m = m + 1 by omega, fac2 m, fac1 m] at h
    rw [show (1+1 : ℕ).factorial = 2 from rfl, Nat.factorial_one] at h
    push_cast at h
    have key : (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+2) * (m.factorial : ℝ)^3) *
        ((omega l m : ℝ) * (2 * ((a+2).factorial : ℝ)) - fval (seg 1 a) m *
          ((a:ℝ)*(a+1)*m^2 + a*(3*a+7)*m + 2*(a+1)*(a+2))) = 0 := by
      linear_combination h
    have hne : (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+2) * (m.factorial : ℝ)^3) ≠ 0 := by
      have := fne m
      positivity
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)
  rcases ha.lt_or_eq with ha2 | ha1
  swap
  · subst ha1
    refine splits_single hP 3 0 (1/6) (by simp) (by simp [BoxProof.card_base]) fun m => ?_
    have h := main m
    have e3 : fval (seg 1 3) m = ((m:ℝ)+3) * (((m:ℝ)+2) * fval (seg 1 1) m) := by
      rw [seg_top (show 1 ≤ 2 + 1 by omega), fval_cons, seg_top (show 1 ≤ 1 + 1 by omega), fval_cons]
      push_cast; ring
    rw [show ((1+2 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial_succ]] at h
    rw [add_zero, base_eq_seg, e3]
    push_cast at h
    linear_combination (1/12 : ℝ) * h
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha2
  set A : ℝ := a*(a+1) with hA
  set B : ℝ := a*(3*a+7) with hB
  set D : ℝ := B^2 - 4*A*(2*(a+1)*(a+2)) with hD
  have hA0 : 0 < A := by rw [hA]; exact mul_pos (by linarith) (by linarith)
  have hD0 : 0 ≤ D := by
    have e : D = a * (a^3 + 10*a^2 + 9*a - 16) := by rw [hD, hA, hB]; ring
    rw [e]
    exact mul_nonneg (by linarith) (by nlinarith)
  set s := Real.sqrt D with hs
  have hs2 : s^2 = D := Real.sq_sqrt hD0
  have hsB : s ≤ B := by
    rw [hs, Real.sqrt_le_left (by rw [hB]; positivity)]
    rw [hD]
    have : 0 ≤ 4*A*(2*((a:ℝ)+1)*(a+2)) := by positivity
    linarith
  have hsU : s ≤ 2*A*(a+1) - B := by
    have h1 : 0 ≤ 2*A*((a:ℝ)+1) - B := by
      have e : 2*A*((a:ℝ)+1) - B = a * (2*a^2 + a - 5) := by rw [hA, hB]; ring
      rw [e]
      exact mul_nonneg (by linarith) (by nlinarith)
    rw [hs, Real.sqrt_le_left h1]
    have e : (2*A*((a:ℝ)+1) - B)^2 - D =
        4*A*(((a:ℝ)+1)*(a-1)*(a-2)*(a+2)) := by rw [hD, hA, hB]; ring
    have : 0 ≤ 4*A*(((a:ℝ)+1)*(a-1)*(a-2)*(a+2)) := by
      have p1 : (0:ℝ) ≤ a - 1 := by linarith
      have p2 : (0:ℝ) ≤ a - 2 := by linarith
      positivity
    linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set r₁ := (B - s)/(2*A) with hr1
  set r₂ := (B + s)/(2*A) with hr2
  have fac : ∀ x : ℝ, A*x^2 + B*x + 2*(a+1)*(a+2) = A * ((x + r₁) * (x + r₂)) := by
    intro x
    have hsum : r₁ + r₂ = B / A := by rw [hr1, hr2]; field_simp; ring
    have hprod : r₁ * r₂ = 2*((a:ℝ)+1)*(a+2) / A := by
      rw [hr1, hr2]
      field_simp
      linear_combination (-1 : ℝ) * hs2 - hD
    have : A * ((x + r₁) * (x + r₂)) = A*x^2 + A*(r₁+r₂)*x + A*(r₁*r₂) := by ring
    rw [this, hsum, hprod]
    field_simp
  refine splits_single hP a ({r₁} + {r₂}) (A / (2 * ((a+2).factorial : ℝ))) (fun x hx => ?_) ?_
    fun m => ?_
  · rcases Multiset.mem_add.1 hx with hx | hx <;> rw [Multiset.mem_singleton.1 hx]
    · constructor
      · exact div_nonneg (by linarith) (by positivity)
      · rw [hr1, div_le_iff₀ (by positivity)]
        have : B - s ≤ B + s := by linarith
        nlinarith
    · constructor
      · exact div_nonneg (by linarith [hs0.trans hsB]) (by positivity)
      · rw [hr2, div_le_iff₀ (by positivity)]
        nlinarith
  · simp only [Multiset.card_add, BoxProof.card_base, Multiset.card_singleton]
  have h := main m
  rw [show (a:ℝ)*(a+1)*m^2 + a*(3*a+7)*m + 2*(a+1)*(a+2)
      = A*(m:ℝ)^2 + B*m + 2*(a+1)*(a+2) by rw [hA, hB], fac] at h
  rw [fval_add, fval_add, base_eq_seg, show fval {r₁} m = (m:ℝ) + r₁ by simp [fval],
    show fval {r₂} m = (m:ℝ) + r₂ by simp [fval]]
  have := fne (a+2)
  field_simp
  linear_combination h

/-- rectangles `(a, a, a)`, `a ≥ 2` -/
theorem three_rect (a : ℕ) (ha : 2 ≤ a) (h0 : l 0 = a) (h1 : l 1 = a) (h2 : l 2 = a)
    (hP : IsNumerator (a + a + a) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  have ebase : base (a+2) = seg 1 a + {((a+1 : ℕ) : ℝ)} + {((a+2 : ℕ) : ℝ)} := by
    rw [base_eq_seg, seg_top (show 1 ≤ a+1+1 by omega), seg_top (show 1 ≤ a+1 by omega)]
    simp only [← Multiset.singleton_add]
    abel
  refine splits_single hP (a+2) (seg 2 a + seg 3 a + {((a+1 : ℕ) : ℝ)})
    (2 / (((a+2).factorial * (a+1).factorial * a.factorial : ℕ) : ℝ)) (fun x hx => ?_) ?_ fun m => ?_
  · have hx' : (0:ℝ) ≤ x ∧ x ≤ a+1 := by
      rcases Multiset.mem_add.1 hx with hx | hx
      · rcases Multiset.mem_add.1 hx with hx | hx
        all_goals
          have h := mem_seg hx
          push_cast at h
          exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · rw [Multiset.mem_singleton.1 hx]
        push_cast
        exact ⟨by positivity, le_rfl⟩
    push_cast
    exact ⟨hx'.1, by linarith [hx'.2]⟩
  · simp only [Multiset.card_add, BoxProof.card_base, card_seg, Multiset.card_singleton]
    omega
  have h := omega_three l m
  have hG : (ThreeRow.G a a a m : ℝ) = 2 * ((m:ℝ)+a+1)^2 * ((m:ℝ)+a+2) := by
    have : ThreeRow.G a a a m = 2 * ((m:ℤ)+a+1)^2 * ((m:ℤ)+a+2) := by
      unfold ThreeRow.G; ring
    rw [this]; push_cast; ring
  rw [h0, h1, h2, hG] at h
  have f1 := seg1 a m
  have f2 := seg2 a m (by omega)
  have f3 := seg3 a m ha
  have e : ((a + m).factorial : ℝ) * ((a+m).factorial : ℝ) * ((a+m).factorial : ℝ)
      = (fval (seg 1 a) m * fval (seg 2 a) m * fval (seg 3 a) m) *
        ((m.factorial : ℝ) * ((m+1).factorial : ℝ) * ((m+2).factorial : ℝ)) := by
    conv_lhs => arg 1; arg 1; rw [f1]
    conv_lhs => arg 1; arg 2; rw [f2]
    conv_lhs => arg 2; rw [f3]
    ring
  rw [e] at h
  have hF : ((m.factorial : ℝ) * ((m+1).factorial : ℝ) * ((m+2).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fne _) (fne _)) (fne _)
  have h' : (omega l m : ℝ) * (((a+2).factorial * (a+1).factorial * a.factorial : ℕ) : ℝ)
      = fval (seg 1 a) m * fval (seg 2 a) m * fval (seg 3 a) m *
        (2 * ((m:ℝ)+a+1)^2 * ((m:ℝ)+a+2)) := by
    apply mul_right_cancel₀ hF
    linear_combination h
  have hK : (((a+2).factorial * (a+1).factorial * a.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
  rw [ebase]
  simp only [fval_add, show ∀ x : ℝ, fval {x} m = (m:ℝ) + x from fun x => by simp [fval]]
  rw [div_mul_eq_mul_div, eq_div_iff hK, h']
  push_cast
  ring

/-- the main case, by the box lemma -/
theorem three_main (a b c : ℕ) (hc : 1 ≤ c) (hb : 2 ≤ b) (hcb : c ≤ b) (hba : b ≤ a)
    (hne : c < a) (h0 : l 0 = a) (h1 : l 1 = b) (h2 : l 2 = c)
    (hP : IsNumerator (a + b + c) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  have ha : 2 ≤ a := hb.trans hba
  have hCs : 0 ≤ ThreeRow.C0 a b c ∧ 0 ≤ ThreeRow.C1 a b c ∧ 0 ≤ ThreeRow.C2 a b c ∧
      0 ≤ ThreeRow.C3 a b c := by
    rcases hba.lt_or_eq with h | h
    · obtain ⟨x, hx⟩ : ∃ x, c = x + 1 := ⟨c - 1, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, b = x + y + 1 := ⟨b - c, by omega⟩
      obtain ⟨z, hz⟩ : ∃ z, a = x + y + z + 2 := ⟨a - b - 1, by omega⟩
      have ea : (a:ℤ) = x + y + z + 2 := by exact_mod_cast hz
      have eb : (b:ℤ) = x + y + 1 := by exact_mod_cast hy
      have ec : (c:ℤ) = x + 1 := by exact_mod_cast hx
      rw [ea, eb, ec]
      exact ⟨ThreeRow.C0_strict x y z, ThreeRow.C1_strict x y z, ThreeRow.C2_strict x y z,
        ThreeRow.C3_strict x y z⟩
    · obtain ⟨x, hx⟩ : ∃ x, c = x + 1 := ⟨c - 1, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, a = x + y + 2 := ⟨a - c - 1, by omega⟩
      have ea : (a:ℤ) = x + y + 2 := by exact_mod_cast hy
      have eb : (b:ℤ) = x + y + 2 := by rw [show b = a by omega]; exact ea
      have ec : (c:ℤ) = x + 1 := by exact_mod_cast hx
      rw [ea, eb, ec]
      exact ⟨ThreeRow.C0_equal x y, ThreeRow.C1_equal x y, ThreeRow.C2_equal x y,
        ThreeRow.C3_equal x y⟩
  set R : Multiset ℝ := seg 1 c + seg 2 a + seg 3 b with hR
  set T : Fin 4 → Multiset ℝ := ![{((1:ℕ):ℝ)} + {((1:ℕ):ℝ)} + {((2:ℕ):ℝ)},
    {((1:ℕ):ℝ)} + {((1:ℕ):ℝ)} + {((a+1:ℕ):ℝ)},
    {((1:ℕ):ℝ)} + {((b+1:ℕ):ℝ)} + {((a+1:ℕ):ℝ)},
    {((c+1:ℕ):ℝ)} + {((b+1:ℕ):ℝ)} + {((a+1:ℕ):ℝ)}] with hT
  set K : ℝ := (((a+2).factorial * (b+1).factorial * c.factorial : ℕ) : ℝ) with hK
  set Dn : ℝ := (a:ℝ)^2 * b * (a - 1) with hDn
  set Cf : Fin 4 → ℝ := ![(ThreeRow.C0 a b c : ℝ), (ThreeRow.C1 a b c : ℝ),
    (ThreeRow.C2 a b c : ℝ), (ThreeRow.C3 a b c : ℝ)] with hCf
  have haR : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hK0 : 0 < K := by
    rw [hK]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)
  have hD0 : 0 < Dn := by
    rw [hDn]
    exact mul_pos (mul_pos (pow_pos (by linarith) 2) (by linarith)) (by linarith)
  -- membership
  have hRm : ∀ x ∈ R, (1:ℝ) ≤ x ∧ x ≤ a + 1 := by
    intro x hx
    have hca : (c:ℝ) ≤ a := by exact_mod_cast (hcb.trans hba)
    have hba' : (b:ℝ) ≤ a := by exact_mod_cast hba
    rcases Multiset.mem_add.1 hx with hx | hx
    · rcases Multiset.mem_add.1 hx with hx | hx
      all_goals
        have h := mem_seg hx
        push_cast at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h := mem_seg hx
      push_cast at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hbase : ∀ t : Multiset ℝ, ∀ x : ℕ, 1 ≤ x → x ≤ a → (x:ℝ) ∈ R + t := by
    intro t x h1x hxa
    refine Multiset.mem_add.2 (Or.inl ?_)
    have mem : ∀ k d : ℕ, k ≤ x → x ≤ d → (x:ℝ) ∈ seg k d := fun k d hk hd =>
      Multiset.mem_map.2 ⟨x - k, Multiset.mem_range.2 (by omega), by rw [Nat.sub_add_cancel hk]⟩
    rcases h1x.lt_or_eq with h | h
    · exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr (mem 2 a h hxa))))
    · exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl (mem 1 c h.le (h ▸ hc)))))
  have hRc : R.card + 3 = a + b + c := by
    simp only [hR, Multiset.card_add, card_seg]
    omega
  have hTc : ∀ i, (T i).card = 3 := by
    intro i
    fin_cases i <;> simp [hT]
  have h1a : (1:ℝ) ≤ a + 1 := by linarith
  have hTm : ∀ i, ∀ x ∈ T i, (1:ℝ) ≤ x ∧ x ≤ a + 1 := by
    have hca : (c:ℝ) ≤ a := by exact_mod_cast (hcb.trans hba)
    have hba' : (b:ℝ) ≤ a := by exact_mod_cast hba
    have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
    intro i x hx
    fin_cases i <;>
      simp only [hT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Multiset.mem_add,
        Multiset.mem_singleton] at hx <;>
      rcases hx with (rfl | rfl) | rfl <;> push_cast <;> constructor <;> linarith
  have hAdm : ∀ i, Adm a (a+b+c) (R + T i) := by
    intro i
    refine ⟨by rw [Multiset.card_add R, hTc]; exact hRc, fun x hx => ?_, fun x h1x hxa =>
      hbase _ x h1x hxa⟩
    rcases Multiset.mem_add.1 hx with hx | hx
    exacts [hRm x hx, hTm i x hx]
  -- domination
  have mono : ∀ (y x x' : ℝ), x ≤ x' →
      Multiset.countP (y < ·) {x} ≤ Multiset.countP (y < ·) ({x'} : Multiset ℝ) := by
    intro y x x' h
    simp only [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]
    split
    · rw [if_pos (by linarith)]
    · exact Nat.zero_le _
  have m1 : ((1:ℕ):ℝ) ≤ ((b+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ b+1 by omega)
  have m1' : ((1:ℕ):ℝ) ≤ ((c+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ c+1 by omega)
  have m2 : ((2:ℕ):ℝ) ≤ ((a+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ a+1 by omega)
  have m3 : ((2:ℕ):ℝ) ≤ ((b+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ b+1 by omega)
  have m4 : ((1:ℕ):ℝ) ≤ ((2:ℕ):ℝ) := by norm_num
  have hlow : ∀ i, Dom (R + T 0) (R + T i) := by
    intro i
    refine ⟨by rw [Multiset.card_add R, Multiset.card_add R, hTc, hTc], fun y => ?_⟩
    rw [Multiset.countP_add _ R, Multiset.countP_add _ R]
    refine Nat.add_le_add_left ?_ _
    fin_cases i <;>
      simp only [hT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Multiset.countP_add]
    · exact le_rfl
    · exact Nat.add_le_add_left (mono y _ _ m2) _
    · have := mono y _ _ m1
      have := mono y _ _ m2
      omega
    · have p := mono y _ _ m1'
      have q := mono y _ _ (show ((1:ℕ):ℝ) ≤ ((b+1:ℕ):ℝ) from m1)
      have r := mono y _ _ m2
      omega
  have hup3 : ∀ i y, Multiset.countP (y < ·) (R + T i) ≤ Multiset.countP (y < ·) (R + T 3) := by
    intro i y
    rw [Multiset.countP_add _ R, Multiset.countP_add _ R]
    refine Nat.add_le_add_left ?_ _
    fin_cases i <;>
      simp only [hT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Multiset.countP_add]
    · have := mono y _ _ m1'
      have := mono y _ _ (m4.trans m3)
      have := mono y _ _ m2
      omega
    · have := mono y _ _ m1'
      have := mono y _ _ m1
      omega
    · have := mono y _ _ m1'
      omega
    · exact le_rfl
  set Y : Multiset ℝ := seg 1 c + seg 1 a + seg 2 b with hY
  have e0 : R + T 0 = ((1:ℕ):ℝ) ::ₘ Y := by
    simp only [hT, Matrix.cons_val, hR, hY]
    rw [seg_bot (show 1 ≤ a by omega), seg_bot (show 2 ≤ b from hb)]
    simp only [← Multiset.singleton_add]
    abel
  have e3 : R + T 3 = ((0:ℝ) ::ₘ Y).map (· + 1) := by
    simp only [hT, Matrix.cons_val, hR, hY]
    rw [Multiset.map_cons, Multiset.map_add, Multiset.map_add, seg_map_succ, seg_map_succ,
      seg_map_succ, seg_top (show 1+1 ≤ c+1 by omega), seg_top (show 1+1 ≤ a+1 by omega),
      seg_top (show 2+1 ≤ b+1 by omega), seg_bot (show 1 ≤ c from hc)]
    simp only [← Multiset.singleton_add]
    rw [show ((0:ℝ) + 1) = ((1:ℕ):ℝ) by norm_num]
    abel
  have hup : ∀ i, Dom (R + T i) ((R + T 0).map (· + 1)) := by
    intro i
    refine ⟨by rw [Multiset.card_map, Multiset.card_add R, Multiset.card_add R, hTc, hTc], fun y => ?_⟩
    refine (hup3 i y).trans ?_
    rw [e3, e0, Multiset.map_cons, Multiset.map_cons, Multiset.countP_cons, Multiset.countP_cons]
    refine Nat.add_le_add_left ?_ _
    split
    · rw [if_pos (by push_cast; linarith)]
    · exact Nat.zero_le _
  refine splits_box hP a (by omega) (R + T 0) (fun i => R + T i) (fun i => Cf i / (K * Dn))
    (fun i => div_nonneg ?_ (mul_pos hK0 hD0).le) (hAdm 0) hAdm hlow hup fun m => ?_
  · obtain ⟨p0, p1, p2, p3⟩ := hCs
    fin_cases i <;> simp only [hCf, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact_mod_cast (by assumption)
  -- the values
  have h := omega_three l m
  rw [h0, h1, h2] at h
  have f1 := seg1 c m
  have f2 := seg2 a m (by omega)
  have f3 := seg3 b m hb
  set F : ℝ := (m.factorial : ℝ) * ((m+1).factorial : ℝ) * ((m+2).factorial : ℝ) with hF
  have e : ((a + m).factorial : ℝ) * ((b+m).factorial : ℝ) * ((c+m).factorial : ℝ)
      = fval R m * F := by
    rw [f1, f2, f3, hR, fval_add, fval_add, hF]
    ring
  rw [e] at h
  have hF0 : F ≠ 0 := mul_ne_zero (mul_ne_zero (fne _) (fne _)) (fne _)
  have h' : (omega l m : ℝ) * K = fval R m * (ThreeRow.G a b c m : ℝ) := by
    apply mul_right_cancel₀ hF0
    linear_combination h
  have dec := congrArg (fun z : ℤ => (z : ℝ)) (ThreeRow.decomposition a b c m)
  push_cast at dec
  have s0 : fval (R + T 0) m = fval R m * (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+2)) := by
    rw [fval_add]; congr 1; simp [hT, fval]; ring
  have s1 : fval (R + T 1) m = fval R m * (((m:ℝ)+1) * ((m:ℝ)+1) * ((m:ℝ)+a+1)) := by
    rw [fval_add]; congr 1; simp [hT, fval]; ring
  have s2 : fval (R + T 2) m = fval R m * (((m:ℝ)+1) * ((m:ℝ)+b+1) * ((m:ℝ)+a+1)) := by
    rw [fval_add]; congr 1; simp [hT, fval]; ring
  have s3 : fval (R + T 3) m = fval R m * (((m:ℝ)+c+1) * ((m:ℝ)+b+1) * ((m:ℝ)+a+1)) := by
    rw [fval_add]; congr 1; simp [hT, fval]; ring
  rw [Fin.sum_univ_four, s0, s1, s2, s3]
  simp only [hCf, Matrix.cons_val]
  have hKD : K * Dn ≠ 0 := (mul_pos hK0 hD0).ne'
  have hK' := hK0.ne'
  have hD' := hD0.ne'
  field_simp
  rw [hDn]
  linear_combination ((a:ℝ)^2 * b * (a - 1)) * h' + fval R m * dec

/-- **Theorem 3.5**: at most three rows. -/
theorem three_rows (l : Fin 3 → ℕ) (hl : Antitone l) (P : ℤ[X])
    (hP : IsNumerator (∑ i, l i) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  have h10 : l 1 ≤ l 0 := hl (by decide)
  have h21 : l 2 ≤ l 1 := hl (by decide)
  rw [Fin.sum_univ_three] at hP
  by_cases hb : l 1 = 0
  · have hc : l 2 = 0 := by omega
    rw [hb, hc, add_zero, add_zero] at hP
    exact three_one (l 0) rfl hb hc hP
  by_cases hc : l 2 = 0
  · rw [hc, add_zero] at hP
    exact three_two (l 0) (l 1) (by omega) h10 rfl rfl hc hP
  by_cases hb1 : l 1 = 1
  · have hc1 : l 2 = 1 := by omega
    rw [hb1, hc1] at hP
    exact three_hook (l 0) (by omega) rfl hb1 hc1 hP
  by_cases hr : l 2 = l 0
  · have e1 : l 1 = l 0 := by omega
    rw [e1, hr] at hP
    exact three_rect (l 0) (by omega) rfl e1 hr hP
  exact three_main (l 0) (l 1) (l 2) (by omega) (by omega) h21 h10 (by omega) rfl rfl rfl hP

end NaturalDescents

#print axioms NaturalDescents.three_rows

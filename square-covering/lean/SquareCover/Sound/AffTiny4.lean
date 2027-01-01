import SquareCover.Sound.AffTiny3

/-! Tiny tilts on a side, part 4: the mass in the two kinds of position. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Row `a` of the window. -/
noncomputable def rr (a : ℕ) (l h : ℝ) : ℝ := if 7 ≤ a ∧ a < 19 then rm (a - 7) l h else 0

/-- Area term. -/
noncomputable def gd (t y : ℝ) : ℝ := 528 * low (co t) (si t) (7 / 4 - y) + 3594 * low (co t) (si t) (13 / 4 - y) + 199 * low (co t) (si t) (17 / 4 - y) +
  4165 * low (co t) (si t) (18 / 4 - y) + 1514 * low (co t) (si t) (19 / 4 - y)

theorem sum_rr (F : ℕ → ℝ) (G : ℕ → ℝ) (h : ∀ j < 12, F j = G (j + 7)) : ∑ j ∈ Finset.range 12, F j = ∑ a ∈ Finset.range 40, if 7 ≤ a ∧ a < 19 then G a else 0 := by
  rw [Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

theorem sum_pick {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) (G : ℕ → ℝ) (p q r s u : ℝ) (h2 : 7 ≤ β + 2 ∧ β + 2 < 19 → G (β + 2) = p) (h1 : 7 ≤ β + 1 ∧ β + 1 < 19 → G (β + 1) = q)
    (h0 : 7 ≤ β ∧ β < 19 → G β = r) (h1' : 7 ≤ β - 1 ∧ β - 1 < 19 → G (β - 1) = s) (h2' : 7 ≤ β - 2 ∧ β - 2 < 19 → G (β - 2) = u)
    (hz : ∀ a, (β + 2 < a ∨ a + 2 < β) → G a = 0) :
    (∑ a ∈ Finset.range 40, if 7 ≤ a ∧ a < 19 then G a else 0) = (if 7 ≤ β + 2 ∧ β + 2 < 19 then p else 0) + (if 7 ≤ β + 1 ∧ β + 1 < 19 then q else 0) +
      (if 7 ≤ β ∧ β < 19 then r else 0) + (if 7 ≤ β - 1 ∧ β - 1 < 19 then s else 0) + (if 7 ≤ β - 2 ∧ β - 2 < 19 then u else 0) := by
  have e : ∀ a ∈ Finset.range 40, (if 7 ≤ a ∧ a < 19 then G a else 0) = (if a = β + 2 then (if 7 ≤ β + 2 ∧ β + 2 < 19 then p else 0) else 0) +
      (if a = β + 1 then (if 7 ≤ β + 1 ∧ β + 1 < 19 then q else 0) else 0) + (if a = β then (if 7 ≤ β ∧ β < 19 then r else 0) else 0) +
      (if a = β - 1 then (if 7 ≤ β - 1 ∧ β - 1 < 19 then s else 0) else 0) + (if a = β - 2 then (if 7 ≤ β - 2 ∧ β - 2 < 19 then u else 0) else 0) := fun a _ => by
    rcases (by omega : a = β + 2 ∨ a = β + 1 ∨ a = β ∨ a = β - 1 ∨ a = β - 2 ∨ (β + 2 < a ∨ a + 2 < β)) with g | g | g | g | g | g
    · subst g; rw [ite_eq_left rfl, ite_eq_right (c := β + 2 = β + 1) (by omega), ite_eq_right (c := β + 2 = β) (by omega), ite_eq_right (c := β + 2 = β - 1) (by omega), ite_eq_right (c := β + 2 = β - 2) (by omega)]
      split_ifs with c; · rw [h2 c]; ring
      · ring
    · subst g; rw [ite_eq_left (c := β + 1 = β + 1) rfl, ite_eq_right (c := β + 1 = β + 2) (by omega), ite_eq_right (c := β + 1 = β) (by omega), ite_eq_right (c := β + 1 = β - 1) (by omega), ite_eq_right (c := β + 1 = β - 2) (by omega)]
      split_ifs with c; · rw [h1 c]; ring
      · ring
    · subst g; rw [ite_eq_left (c := a = a) rfl, ite_eq_right (c := a = a + 2) (by omega), ite_eq_right (c := a = a + 1) (by omega), ite_eq_right (c := a = a - 1) (by omega), ite_eq_right (c := a = a - 2) (by omega)]
      split_ifs with c; · rw [h0 c]; ring
      · ring
    · subst g; rw [ite_eq_left (c := β - 1 = β - 1) rfl, ite_eq_right (c := β - 1 = β + 2) (by omega), ite_eq_right (c := β - 1 = β + 1) (by omega), ite_eq_right (c := β - 1 = β) (by omega), ite_eq_right (c := β - 1 = β - 2) (by omega)]
      split_ifs with c; · rw [h1' c]; ring
      · ring
    · subst g; rw [ite_eq_left (c := β - 2 = β - 2) rfl, ite_eq_right (c := β - 2 = β + 2) (by omega), ite_eq_right (c := β - 2 = β + 1) (by omega), ite_eq_right (c := β - 2 = β) (by omega), ite_eq_right (c := β - 2 = β - 1) (by omega)]
      split_ifs with c; · rw [h2' c]; ring
      · ring
    · rw [ite_eq_right (c := a = β + 2) (by omega), ite_eq_right (c := a = β + 1) (by omega), ite_eq_right (c := a = β) (by omega), ite_eq_right (c := a = β - 1) (by omega), ite_eq_right (c := a = β - 2) (by omega), hz a g]
      simp
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  rw [ite_eq_left (c := β + 2 < 40) (by omega), ite_eq_left (c := β + 1 < 40) (by omega), ite_eq_left (c := β < 40) (by omega), ite_eq_left (c := β - 1 < 40) (by omega),
    ite_eq_left (c := β - 2 < 40) (by omega)]

/-- Mass of the two integer lines `x = 11/4, 15/4`. -/
noncomputable def vm (l h : ℝ) : ℝ := cu linv h - cu linv l

section
variable {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) {x : ℝ} (x0 : 2 ≤ x) (x1 : x ≤ 7 / 2)
include t0 t1 x0 x1

theorem pos_sum {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 6) {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) (lo hi : ℕ → ℝ) (hr : ∀ a, β - 2 ≤ a → a ≤ β + 2 → lo a ≤ hi a ∧
      ∀ u, (u, (a : ℝ) / 4) ∈ openSq 1 (x, y) (co t) (si t) → lo a ≤ u ∧ u ≤ hi a)
    (hz : ∀ a : ℕ, (β + 2 < a ∨ a + 2 < β) → (co t + si t) / 2 ≤ |(a : ℝ) / 4 - y|)
    {l h l' h' : ℝ} (v1 : l ≤ h ∧ ∀ u, ((11 : ℝ) / 4, u) ∈ openSq 1 (x, y) (co t) (si t) → l ≤ u ∧ u ≤ h)
    (v2 : l' ≤ h' ∧ ∀ u, ((15 : ℝ) / 4, u) ∈ openSq 1 (x, y) (co t) (si t) → l' ≤ u ∧ u ≤ h')
    (v3 : (co t + si t) / 2 ≤ x - 7 / 4 ∧ (co t + si t) / 2 ≤ 19 / 4 - x) :
    sideM.win.measure 10000 (openSq 1 (x, y) (co t) (si t)) ≤ ENNReal.ofReal ((rr (β + 2) (lo (β + 2)) (hi (β + 2)) + rr (β + 1) (lo (β + 1)) (hi (β + 1)) + rr β (lo β) (hi β) +
      rr (β - 1) (lo (β - 1)) (hi (β - 1)) + rr (β - 2) (lo (β - 2)) (hi (β - 2)) + (vm l h + vm l' h') + (10000 - gd t y)) / 10000) := by
  classical
  let L : ℕ → ℝ := fun a => if β - 2 ≤ a ∧ a ≤ β + 2 then lo a else 0
  let H : ℕ → ℝ := fun a => if β - 2 ≤ a ∧ a ≤ β + 2 then hi a else 0
  let L' : ℕ → ℝ := fun a => if a = 11 then l else if a = 15 then l' else 0
  let H' : ℕ → ℝ := fun a => if a = 11 then h else if a = 15 then h' else 0
  have far := fun {p : ℝ × ℝ} (hp : p ∈ openSq 1 (x, y) (co t) (si t)) => far_h t0 t1 hp
  have A := side_sum (z := (x, y)) (co_pos t0 t1) (si_pos t0 t1) (co_si t0 t1) ⟨by simp only; linarith, by simp only; linarith⟩ L H
    (fun a => if a % 4 = 3 then L' a else -10) (fun a => if a % 4 = 3 then H' a else 20) (fun a => by
      simp only [L, H]
      split_ifs with c
      · exact hr a c.1 c.2
      · refine ⟨le_rfl, fun u hu => absurd (far hu).2 (not_lt.2 (hz a (by omega)))⟩) (fun a => by
      simp only [L', H']
      split_ifs with c c1 c2
      · subst c1; exact_mod_cast v1
      · subst c2; exact_mod_cast v2
      · refine ⟨le_rfl, fun u hu => absurd (far hu).1 (not_lt.2 ?_)⟩
        simp only
        rcases (by omega : a ≤ 7 ∨ 19 ≤ a) with g | g
        · have : (a : ℝ) ≤ 7 := by exact_mod_cast g
          rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _); linarith [v3.1]
        · have : (19 : ℝ) ≤ a := by exact_mod_cast g
          refine le_trans ?_ (le_abs_self _); linarith [v3.2]
      · refine ⟨by norm_num, fun u hu => ?_⟩
        have a := abs_lt.1 (far hu).2
        have b := co_pos t0 t1
        have b' := si_pos t0 t1
        have e := half_w t0 t1
        have e' := (hh_bd t0 t1).2
        simp only at a
        constructor <;> linarith [a.1, a.2])
  refine A.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_of_eq ?_) (by norm_num)))
  have e2 : ∑ m ∈ Finset.range 10, (cu linv (if (4 * m + 3) % 4 = 3 then H' (4 * m + 3) else 20) - cu linv (if (4 * m + 3) % 4 = 3 then L' (4 * m + 3) else -10)) = vm l h + vm l' h' := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, L', H', vm]; norm_num
  have e1 : ∑ j ∈ Finset.range 12, (cu (rowv j) (H (j + 7)) - cu (rowv j) (L (j + 7))) = rr (β + 2) (lo (β + 2)) (hi (β + 2)) + rr (β + 1) (lo (β + 1)) (hi (β + 1)) + rr β (lo β) (hi β) +
      rr (β - 1) (lo (β - 1)) (hi (β - 1)) + rr (β - 2) (lo (β - 2)) (hi (β - 2)) := by
    rw [sum_rr _ (fun a => rm (a - 7) (L a) (H a)) fun j _ => by rw [Nat.add_sub_cancel]; rfl]
    have LH : ∀ a, β - 2 ≤ a → a ≤ β + 2 → L a = lo a ∧ H a = hi a := fun a g1 g2 => ⟨ite_eq_left ⟨g1, g2⟩, ite_eq_left ⟨g1, g2⟩⟩
    exact sum_pick hβ hβ' _ _ _ _ _ _ (fun _ => by rw [(LH _ (by omega) (by omega)).1, (LH _ (by omega) (by omega)).2]) (fun _ => by rw [(LH _ (by omega) (by omega)).1, (LH _ (by omega) (by omega)).2])
      (fun _ => by rw [(LH _ (by omega) (by omega)).1, (LH _ (by omega) (by omega)).2]) (fun _ => by rw [(LH _ (by omega) (by omega)).1, (LH _ (by omega) (by omega)).2])
      (fun _ => by rw [(LH _ (by omega) (by omega)).1, (LH _ (by omega) (by omega)).2]) (fun a ha => by
        have g : ¬ (β - 2 ≤ a ∧ a ≤ β + 2) := by omega
        simp only [L, H]; rw [ite_eq_right g, ite_eq_right g]; exact rm_nil _ _)
  rw [e1, e2]; rfl

end

end SquareCover.Sound

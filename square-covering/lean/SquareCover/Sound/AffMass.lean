import SquareCover.Sound.AffGlued

/-! The mass of the box: `k² + 26671/8000`. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Folded sums over the cells of `[0, 8 + t]`: two ends and `t` periods. -/
theorem sum_fo_aux (p N t : ℕ) (hp : p % 4 = 0) (hN : N = p + (4 * t + p)) (G : ℕ → ℕ) (g : ℕ → ℕ) (hG : ∀ i, p ≤ i → G i = g (i % 4)) (hg : g 0 = g 3 ∧ g 1 = g 2) :
    ∑ a ∈ Finset.range (N), G (if 2 * a < N then a else N - 1 - a) = 2 * ∑ i ∈ Finset.range p, G i + t * ∑ r ∈ Finset.range 4, g r := by
  subst hN
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∑ a ∈ Finset.range p, G (if 2 * a < p + (4 * t + p) then a else p + (4 * t + p) - 1 - a) = ∑ i ∈ Finset.range p, G i :=
    Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (by have := Finset.mem_range.1 ha; omega)]
  have e3 : ∑ a ∈ Finset.range p, G (if 2 * (p + (4 * t + a)) < p + (4 * t + p) then p + (4 * t + a) else p + (4 * t + p) - 1 - (p + (4 * t + a))) =
      ∑ i ∈ Finset.range p, G i := by
    rw [← Finset.sum_range_reflect G p]
    exact Finset.sum_congr rfl fun a ha => by
      have := Finset.mem_range.1 ha
      rw [ite_eq_right (by omega)]; congr 1; omega
  have e2 : ∑ a ∈ Finset.range (4 * t), G (if 2 * (p + a) < p + (4 * t + p) then p + a else p + (4 * t + p) - 1 - (p + a)) = t * ∑ r ∈ Finset.range 4, g r := by
    have : ∀ a ∈ Finset.range (4 * t), G (if 2 * (p + a) < p + (4 * t + p) then p + a else p + (4 * t + p) - 1 - (p + a)) = g (a % 4) := fun a ha => by
      have := Finset.mem_range.1 ha
      split_ifs with h
      · rw [hG _ (by omega)]; congr 1; omega
      · rw [hG _ (by omega)]
        have h4 := Nat.mod_lt a (show 0 < 4 by norm_num)
        rw [show (p + (4 * t + p) - 1 - (p + a)) % 4 = 3 - a % 4 by omega]
        generalize a % 4 = m at h4
        interval_cases m
        exacts [hg.1.symm, hg.2.symm, hg.2, hg.1]
    rw [Finset.sum_congr rfl this]
    clear e1 e3 this
    clear * -
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 4 * (t + 1) = 4 * t + 4 by ring, Finset.sum_range_add, ih, add_mul, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun a ha => by have := Finset.mem_range.1 ha; congr 1; omega
  rw [e1, e2, e3]; ring

/-- The same over the lines. -/
theorem sum_fl_aux (p N t : ℕ) (hp : p % 4 = 0) (hN : N + 1 = p + (4 * t + 1 + p)) (G : ℕ → ℕ) (x : ℕ) (hG : ∀ i, p ≤ i → G i = if i % 4 = 0 then x else 0) :
    ∑ a ∈ Finset.range (N + 1), G (if 2 * a ≤ N then a else N - a) = 2 * ∑ i ∈ Finset.range p, G i + (t + 1) * x := by
  have hN' : N = p + (4 * t + p) := by omega
  rw [hN, Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∑ a ∈ Finset.range p, G (if 2 * a ≤ N then a else N - a) = ∑ i ∈ Finset.range p, G i :=
    Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (by have := Finset.mem_range.1 ha; omega)]
  have e3 : ∑ a ∈ Finset.range p, G (if 2 * (p + (4 * t + 1 + a)) ≤ N then p + (4 * t + 1 + a) else N - (p + (4 * t + 1 + a))) =
      ∑ i ∈ Finset.range p, G i := by
    rw [← Finset.sum_range_reflect G p]
    exact Finset.sum_congr rfl fun a ha => by
      have := Finset.mem_range.1 ha
      rw [ite_eq_right (by omega)]; congr 1; omega
  have e2 : ∑ a ∈ Finset.range (4 * t + 1), G (if 2 * (p + a) ≤ N then p + a else N - (p + a)) = (t + 1) * x := by
    have : ∀ a ∈ Finset.range (4 * t + 1), G (if 2 * (p + a) ≤ N then p + a else N - (p + a)) = if a % 4 = 0 then x else 0 := fun a ha => by
      have := Finset.mem_range.1 ha
      split_ifs with h h' h' <;> rw [hG _ (by omega)]
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl this]
    clear e1 e3 this hN hN'
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 4 * (t + 1) + 1 = 4 * t + 1 + 4 by ring, Finset.sum_range_add, ih, add_mul (t + 1) 1, one_mul]
      congr 1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      split_ifs <;> omega
  rw [e1, e2, e3]; ring

theorem sum_fo (t : ℕ) (G : ℕ → ℕ) (g : ℕ → ℕ) (hG : ∀ i, 16 ≤ i → G i = g (i % 4)) (hg : g 0 = g 3 ∧ g 1 = g 2) :
    ∑ a ∈ Finset.range (32 + 4 * t), G (if 2 * a < 32 + 4 * t then a else 32 + 4 * t - 1 - a) = 2 * ∑ i ∈ Finset.range 16, G i + t * ∑ r ∈ Finset.range 4, g r :=
  sum_fo_aux 16 _ t (by norm_num) (by ring) G g hG hg
theorem sum_fl (t : ℕ) (G : ℕ → ℕ) (x : ℕ) (hG : ∀ i, 16 ≤ i → G i = if i % 4 = 0 then x else 0) :
    ∑ a ∈ Finset.range (32 + 4 * t + 1), G (if 2 * a ≤ 32 + 4 * t then a else 32 + 4 * t - a) = 2 * ∑ i ∈ Finset.range 16, G i + (t + 1) * x :=
  sum_fl_aux 16 _ t (by norm_num) (by ring) G x hG

def foN (n a : ℕ) : ℕ := if 2 * a < n then a else n - 1 - a
def flN (n a : ℕ) : ℕ := if 2 * a ≤ n then a else n - a

theorem total_arith (t C H : ℕ) (h : C + 8 * H = 2559503) : 2 * (2 * C + 4 * t * 72463) + t * (4 * (2 * 72463 + 4 * t * 10000)) +
    8 * (2 * (2 * H + t * 54074) + (t + 1) * (2 * 33463)) = 160000 * (t + 8) ^ 2 + 533420 := by
  calc _ = 4 * (C + 8 * H) + (160000 * t ^ 2 + 2560000 * t + 535408) := by ring
    _ = _ := by rw [h]; ring

theorem box_total (t : ℕ) : ∑ a ∈ Finset.range (32 + 4 * t), ∑ b ∈ Finset.range (32 + 4 * t), cr (foN (32 + 4 * t) a) (foN (32 + 4 * t) b) +
    8 * ∑ a ∈ Finset.range (32 + 4 * t + 1), ∑ b ∈ Finset.range (32 + 4 * t), cl (flN (32 + 4 * t) a) (foN (32 + 4 * t) b) = 160000 * (t + 8) ^ 2 + 533420 := by
  -- inner sums
  have r1 : ∀ i, ∑ b ∈ Finset.range (32 + 4 * t), cr i (foN (32 + 4 * t) b) = 2 * ∑ j ∈ Finset.range 16, cr i j + 4 * t * sr i := fun i => by
    have := sum_fo t (fun j => cr i j) (fun _ => sr i) (fun j hj => by rw [cr_symm, cr_side hj]) ⟨rfl, rfl⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    unfold foN; rw [this]; ring
  have r2 : ∑ a ∈ Finset.range (32 + 4 * t), (2 * ∑ j ∈ Finset.range 16, cr (foN (32 + 4 * t) a) j + 4 * t * sr (foN (32 + 4 * t) a)) =
      2 * ∑ i ∈ Finset.range 16, (2 * ∑ j ∈ Finset.range 16, cr i j + 4 * t * sr i) + t * (4 * (2 * ∑ j ∈ Finset.range 16, sr j + 4 * t * 10000)) := by
    have := sum_fo t (fun i => 2 * ∑ j ∈ Finset.range 16, cr i j + 4 * t * sr i) (fun _ => 2 * ∑ j ∈ Finset.range 16, sr j + 4 * t * 10000)
      (fun i hi => by rw [sr_top (by omega), Finset.sum_congr rfl fun j _ => cr_side hi]) ⟨rfl, rfl⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    unfold foN; exact this
  have r3 : ∀ j, ∑ b ∈ Finset.range (32 + 4 * t), cl j (foN (32 + 4 * t) b) = 2 * ∑ i ∈ Finset.range 16, cl j i + t * ∑ r ∈ Finset.range 4, sh j r := fun j => by
    have := sum_fo t (fun i => cl j i) (fun r => sh j r) (fun i hi => by rw [cl_eq, ite_eq_left hi]) ⟨sh_cls (by omega), sh_cls (by omega)⟩
    unfold foN; exact this
  have r4 : ∑ a ∈ Finset.range (32 + 4 * t + 1), (2 * ∑ i ∈ Finset.range 16, cl (flN (32 + 4 * t) a) i + t * ∑ r ∈ Finset.range 4, sh (flN (32 + 4 * t) a) r) =
      2 * ∑ j ∈ Finset.range 16, (2 * ∑ i ∈ Finset.range 16, cl j i + t * ∑ r ∈ Finset.range 4, sh j r) + (t + 1) * (2 * ∑ i ∈ Finset.range 16, sv i) := by
    have := sum_fl t (fun j => 2 * ∑ i ∈ Finset.range 16, cl j i + t * ∑ r ∈ Finset.range 4, sh j r) (2 * ∑ i ∈ Finset.range 16, sv i) (fun j hj => by
      have z : ∑ r ∈ Finset.range 4, sh j r = 0 := Finset.sum_eq_zero fun r _ => sh_top r (by omega)
      rw [z, mul_zero, add_zero]
      split_ifs with h
      · have z : ∀ i ∈ Finset.range 16, cl j i = sv i := fun i hi => by
          have := Finset.mem_range.1 hi
          rw [cl_eq, ite_eq_right (by omega), ite_eq_left hj, ite_eq_left h]
        rw [Finset.sum_congr rfl z]
      · have z : ∑ i ∈ Finset.range 16, cl j i = 0 := Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_range.1 hi
          rw [cl_eq, ite_eq_right (by omega), ite_eq_left hj, ite_eq_right h]
        rw [z])
    unfold flN; exact this
  rw [Finset.sum_congr rfl fun a _ => r1 (foN (32 + 4 * t) a), r2, Finset.sum_congr rfl fun a _ => r3 (flN (32 + 4 * t) a), r4]
  clear r1 r2 r3 r4
  have n1 : ∑ i ∈ Finset.range 16, sr i = 72463 := by decide +kernel
  have n2 : ∑ i ∈ Finset.range 16, sv i = 33463 := by decide +kernel
  have n3 : ∑ j ∈ Finset.range 16, ∑ r ∈ Finset.range 4, sh j r = 54074 := by decide +kernel
  have n4 : ∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16, cr i j + 8 * ∑ j ∈ Finset.range 16, ∑ i ∈ Finset.range 16, cl j i = 2559503 := by decide +kernel
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [n1, n2, n3]
  exact total_arith t _ _ n4

end SquareCover.Sound

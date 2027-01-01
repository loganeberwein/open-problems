import SquareCover.Sound.AffArea

/-! The sum over the 7 × 7 cells in the second-order checker. -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

theorem rowq_sound (R : Aff.Rect) (st Y : ℕ) : ∀ (f X : ℕ) (k : List ℕ → Bool), Aff.rowq R st Y f X k = true →
    k ((List.range f).map fun i => Aff.quad R (X + i * st) Y) = true
  | 0, X, k, h => h
  | f + 1, X, k, h => by
    rw [Aff.rowq, aforce_eq] at h
    have := rowq_sound R st Y f _ _ h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    convert this using 3
    · simp
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; ring

/-- Bounds for the packed cells. -/
def SmallC (c : ℕ × ℕ) : Prop := ∀ m, dig c.1 m ≤ 32768 ∧ dig c.2 m ≤ 32768 ∧ (5760 ≤ m → dig c.1 m = 0 ∧ dig c.2 m = 0)

theorem addP {p P q b : ℕ} (hp : ∀ m, dig p m ≤ b) (hP : ∀ m, dig P m ≤ 32768) (hq : q ≤ 2097152) (hb : b + 2 ^ 36 < 2 ^ 48) (m : ℕ) :
    dig (p + P * q) m = dig p m + q * dig P m ∧ dig p m + q * dig P m ≤ b + 2 ^ 36 := by
  have bd : ∀ m, dig p m + q * dig P m ≤ b + 2 ^ 36 := by
    intro m
    have a1 := hp m
    have a2 := Nat.mul_le_mul hq (hP m)
    norm_num at a2 ⊢; omega
  refine ⟨?_, bd m⟩
  rw [mul_comm]; exact lemma4b p P q (fun i => (bd i).trans_lt hb) m

theorem rowc_sound {den : ℕ} (hd : 0 < den) : ∀ (cells : List (ℕ × ℕ)) (fa fb fc fd : ℕ → ℕ) (p n b : ℕ) (k : ℕ → ℕ → Bool),
    (∀ c ∈ cells, SmallC c) → BP p n b → b + cells.length * 2 ^ 36 < 2 ^ 48 →
    Aff.rowc den cells ((List.range (cells.length + 1)).map fa) ((List.range (cells.length + 1)).map fb)
      ((List.range (cells.length + 1)).map fc) ((List.range (cells.length + 1)).map fd) p n k = true →
    ∃ (p' n' : ℕ) (q q' : ℕ → ℕ), k p' n' = true ∧ BP p' n' (b + cells.length * 2 ^ 36) ∧
      (∀ m, (dig p' m : ℝ) - dig n' m = dig p m - dig n m +
        ∑ i ∈ Finset.range cells.length, ((dig (cells.getD i (0, 0)).1 m : ℝ) * q i - dig (cells.getD i (0, 0)).2 m * q' i)) ∧
      ∀ i < cells.length, (fb (i + 1) + fa i) - (fa (i + 1) + fb i) ≤ den * q i ∧ q' i * den ≤ (fd (i + 1) + fc i) - (fc (i + 1) + fd i)
  | [], fa, fb, fc, fd, p, n, b, k, _, hb, _, h => by
    refine ⟨p, n, fun _ => 0, fun _ => 0, ?_, by simpa using hb, fun m => by simp, fun i hi => absurd hi (by simp)⟩
    simpa [Aff.rowc] using h
  | (P, M) :: r, fa, fb, fc, fd, p, n, b, k, hs, hb, hl, h => by
    have e : ∀ f : ℕ → ℕ, (List.range ((P, M) :: r).length.succ).map f = f 0 :: f 1 :: (List.range r.length).map fun i => f (i + 2) := by
      intro f
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have e' : ∀ f : ℕ → ℕ, f 1 :: ((List.range r.length).map fun i => f (i + 2)) = (List.range (r.length + 1)).map fun i => f (i + 1) := by
      intro f
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [show ((P, M) :: r).length + 1 = ((P, M) :: r).length.succ from rfl, e, e, e, e, Aff.rowc] at h
    have hr : ∀ c ∈ r, SmallC c := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    have hPM := hs (P, M) (List.mem_cons_self)
    rw [List.length_cons] at hl ⊢
    have el : b + (r.length + 1) * 2 ^ 36 = b + 2 ^ 36 + r.length * 2 ^ 36 := by ring
    rw [el] at hl ⊢
    have b36 : b + 2 ^ 36 < 2 ^ 48 := lt_of_le_of_lt (Nat.le_add_right _ _) hl
    -- one cell, then the rest
    have rest : ∀ (p1 n1 q0 q0' : ℕ), BP p1 n1 (b + 2 ^ 36) →
        (∀ m, (dig p1 m : ℝ) - dig n1 m = dig p m - dig n m + ((dig P m : ℝ) * q0 - dig M m * q0')) →
        ((fb 1 + fa 0) - (fa 1 + fb 0) ≤ den * q0 ∧ q0' * den ≤ (fd 1 + fc 0) - (fc 1 + fd 0)) →
        Aff.rowc den r (fa 1 :: (List.range r.length).map fun i => fa (i + 2)) (fb 1 :: (List.range r.length).map fun i => fb (i + 2))
          (fc 1 :: (List.range r.length).map fun i => fc (i + 2)) (fd 1 :: (List.range r.length).map fun i => fd (i + 2)) p1 n1 k = true →
        ∃ (p' n' : ℕ) (q q' : ℕ → ℕ), k p' n' = true ∧ BP p' n' (b + 2 ^ 36 + r.length * 2 ^ 36) ∧
          (∀ m, (dig p' m : ℝ) - dig n' m = dig p m - dig n m +
            ∑ i ∈ Finset.range (r.length + 1), ((dig (((P, M) :: r).getD i (0, 0)).1 m : ℝ) * q i - dig (((P, M) :: r).getD i (0, 0)).2 m * q' i)) ∧
          ∀ i < r.length + 1, (fb (i + 1) + fa i) - (fa (i + 1) + fb i) ≤ den * q i ∧ q' i * den ≤ (fd (i + 1) + fc i) - (fc (i + 1) + fd i) := by
      intro p1 n1 q0 q0' B1 V1 I1 h
      rw [e', e', e', e'] at h
      obtain ⟨p', n', q, q', hk, B, V, I⟩ := rowc_sound hd r _ _ _ _ p1 n1 _ k hr B1 hl h
      refine ⟨p', n', fun i => i.casesOn q0 q, fun i => i.casesOn q0' q', hk, B, fun m => ?_, fun i hi => ?_⟩
      · rw [V m, V1 m, Finset.sum_range_succ']
        change _ + ∑ i ∈ Finset.range r.length, ((dig (r.getD i (0, 0)).1 m : ℝ) * q i - dig (r.getD i (0, 0)).2 m * q' i) =
          _ + (∑ i ∈ Finset.range r.length, ((dig (r.getD i (0, 0)).1 m : ℝ) * q i - dig (r.getD i (0, 0)).2 m * q' i) + ((dig P m : ℝ) * q0 - dig M m * q0'))
        ring
      · cases i with
        | zero => exact I1
        | succ i => exact I i (by omega)
    split at h
    · next hu =>
      exact rest p n 0 0 (hb.mono (Nat.le_add_right _ _)) (fun m => by simp) ⟨by omega, by omega⟩ h
    · next u hu =>
      simp only [aforce_eq] at h
      split at h
      · next hq =>
        rw [Bool.and_eq_true] at hq
        have q1 := Nat.le_of_ble_eq_true hq.1
        have q2 := Nat.le_of_ble_eq_true hq.2
        have K1 := addP (q := (u + den) / den) (fun m => (hb m).1) (fun m => (hPM m).1) q1 b36
        have K2 := addP (q := ((fd 1 + fc 0) - (fc 1 + fd 0)) / den) (fun m => (hb m).2.1) (fun m => (hPM m).2.1) q2 b36
        refine rest _ _ ((u + den) / den) (((fd 1 + fc 0) - (fc 1 + fd 0)) / den)
          (fun m => ⟨by rw [(K1 m).1]; exact (K1 m).2, by rw [(K2 m).1]; exact (K2 m).2, fun g => ?_⟩) (fun m => ?_) ⟨?_, Nat.div_mul_le_self _ _⟩ h
        · rw [(K1 m).1, (K2 m).1, ((hb m).2.2 g).1, ((hb m).2.2 g).2, ((hPM m).2.2 g).1, ((hPM m).2.2 g).2]; simp
        · rw [(K1 m).1, (K2 m).1]; push_cast; ring
        · rw [hu]
          have a1 := Nat.div_add_mod (u + den) den
          have a2 := Nat.mod_lt (u + den) hd
          omega
      · simp at h

/-- The sum over the rows. -/
theorem cellsum_sound {R R' : Aff.Rect} {den st Y0 : ℕ} (hd : 0 < den) : ∀ (rows : List (List (ℕ × ℕ))) (Y p n b : ℕ) (k : ℕ → ℕ → Bool),
    (∀ row ∈ rows, row.length = 7 ∧ ∀ c ∈ row, SmallC c) → BP p n b → b + rows.length * 2 ^ 39 < 2 ^ 48 →
    Aff.cellsum R R' den st Y0 rows Y ((List.range 8).map fun i => Aff.quad R (Y0 + i * st) Y) ((List.range 8).map fun i => Aff.quad R' (Y0 + i * st) Y) p n k = true →
    ∃ (p' n' : ℕ) (q q' : ℕ → ℕ → ℕ), k p' n' = true ∧ BP p' n' (b + rows.length * 2 ^ 39) ∧
      (∀ m, (dig p' m : ℝ) - dig n' m = dig p m - dig n m + ∑ j ∈ Finset.range rows.length, ∑ i ∈ Finset.range 7,
        ((dig ((rows.getD j []).getD i (0, 0)).1 m : ℝ) * q j i - dig ((rows.getD j []).getD i (0, 0)).2 m * q' j i)) ∧
      ∀ j < rows.length, ∀ i < 7,
        (Aff.quad R (Y0 + (i + 1) * st) (Y + (j + 1) * st) + Aff.quad R (Y0 + i * st) (Y + j * st)) -
          (Aff.quad R (Y0 + (i + 1) * st) (Y + j * st) + Aff.quad R (Y0 + i * st) (Y + (j + 1) * st)) ≤ den * q j i ∧
        q' j i * den ≤ (Aff.quad R' (Y0 + (i + 1) * st) (Y + (j + 1) * st) + Aff.quad R' (Y0 + i * st) (Y + j * st)) -
          (Aff.quad R' (Y0 + (i + 1) * st) (Y + j * st) + Aff.quad R' (Y0 + i * st) (Y + (j + 1) * st))
  | [], Y, p, n, b, k, _, hb, _, h => by
    refine ⟨p, n, fun _ _ => 0, fun _ _ => 0, ?_, by simpa using hb, fun m => by simp, fun i hi => absurd hi (by simp)⟩
    simpa [Aff.cellsum] using h
  | row :: rs, Y, p, n, b, k, hs, hb, hl, h => by
    rw [Aff.cellsum, aforce_eq] at h
    have h := rowq_sound _ _ _ _ _ _ h
    have h := rowq_sound _ _ _ _ _ _ h
    obtain ⟨h7, hr⟩ := hs row List.mem_cons_self
    rw [List.length_cons] at hl ⊢
    have el : b + (rs.length + 1) * 2 ^ 39 = b + 2 ^ 39 + rs.length * 2 ^ 39 := by ring
    rw [el] at hl ⊢
    have b39 : b + 2 ^ 39 < 2 ^ 48 := lt_of_le_of_lt (Nat.le_add_right _ _) hl
    have e36 : row.length * 2 ^ 36 ≤ 2 ^ 39 := by rw [h7]; norm_num
    rw [show (8 : ℕ) = row.length + 1 by rw [h7]] at h
    obtain ⟨p1, n1, q1, q1', h, B1, V1, I1⟩ := rowc_sound hd row _ _ _ _ p n b _ hr hb ((Nat.add_le_add_left e36 b).trans_lt b39) h
    rw [show row.length + 1 = 8 by rw [h7]] at h
    have B1 := B1.mono (Nat.add_le_add_left e36 b)
    obtain ⟨p', n', q, q', hk, B, V, I⟩ := cellsum_sound hd rs (Y + st) p1 n1 _ k (fun r hr => hs r (List.mem_cons_of_mem _ hr)) B1 hl h
    refine ⟨p', n', fun j => j.casesOn q1 q, fun j => j.casesOn q1' q', hk, B, fun m => ?_, fun j hj i hi => ?_⟩
    · rw [V m, V1 m, h7, Finset.sum_range_succ' _ rs.length]
      change _ + ∑ j ∈ Finset.range rs.length, ∑ i ∈ Finset.range 7,
          ((dig ((rs.getD j []).getD i (0, 0)).1 m : ℝ) * q j i - dig ((rs.getD j []).getD i (0, 0)).2 m * q' j i) =
        _ + (∑ j ∈ Finset.range rs.length, ∑ i ∈ Finset.range 7,
          ((dig ((rs.getD j []).getD i (0, 0)).1 m : ℝ) * q j i - dig ((rs.getD j []).getD i (0, 0)).2 m * q' j i) +
          ∑ i ∈ Finset.range 7, ((dig (row.getD i (0, 0)).1 m : ℝ) * q1 i - dig (row.getD i (0, 0)).2 m * q1' i))
      ring
    · cases j with
      | zero =>
        have := I1 i (by rw [h7]; exact hi)
        simpa using this
      | succ j =>
        have := I j (by omega) i hi
        have e1 : Y + st + (j + 1) * st = Y + (j + 1 + 1) * st := by ring
        have e2 : Y + st + j * st = Y + (j + 1) * st := by ring
        rw [e1, e2] at this
        exact this

end SquareCover.Sound

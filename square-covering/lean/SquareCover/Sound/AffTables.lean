import SquareCover.Sound.AffGlue

/-! A kernel test that packed tables belong to a plane model. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- A plane model near the origin in natural coordinates, shifted by 40 quarters. -/
structure NM where
  rho : ℕ → ℕ → ℕ
  V : ℕ → ℕ → ℕ
  H : ℕ → ℕ → ℕ

structure NM.Rep (N : NM) (E : PM) : Prop where
  rho : ∀ p q : ℕ, E.rho ((p : ℤ) - 40) ((q : ℤ) - 40) = N.rho p q
  V : ∀ p q : ℕ, E.V ((p : ℤ) - 40) ((q : ℤ) - 40) = N.V p q
  H : ∀ p q : ℕ, E.H ((p : ℤ) - 40) ((q : ℤ) - 40) = N.H p q

def NM.r (N : NM) (r a b : ℕ) : ℕ := match r with
  | 0 => N.rho (a + 33) (b + 33) | 1 => N.rho (b + 33) (66 - a) | 2 => N.rho (66 - a) (66 - b) | _ => N.rho (66 - b) (a + 33)
def NM.v (N : NM) (r a b : ℕ) : ℕ := match r with
  | 0 => N.V (a + 33) (b + 33) | 1 => N.H (67 - a) (b + 33) | 2 => N.V (67 - a) (66 - b) | _ => N.H (a + 33) (66 - b)
def NM.h (N : NM) (r a b : ℕ) : ℕ := match r with
  | 0 => N.H (a + 33) (b + 33) | 1 => N.V (a + 33) (66 - b) | 2 => N.H (67 - a) (66 - b) | _ => N.V (67 - a) (b + 33)

theorem NM.wins {N : NM} {E : PM} (h : N.Rep E) {r a b : ℕ} (hr : r < 4) (ha : a ≤ 40) (hb : b ≤ 40) :
    (E.wins r).rho a b = N.r r a b ∧ (E.wins r).V a b = N.v r a b ∧ (E.wins r).H a b = N.h r a b := by
  have c1 : ∀ a : ℕ, (((a + 33 : ℕ) : ℤ) - 40) = (a : ℤ) - 7 := fun a => by push_cast; ring
  have c2 : ∀ a : ℕ, a ≤ 40 → (((66 - a : ℕ) : ℤ) - 40) = 26 - a := fun a h => by omega
  have c3 : ∀ a : ℕ, a ≤ 40 → (((67 - a : ℕ) : ℤ) - 40) = 27 - a := fun a h => by omega
  interval_cases r <;> simp only [NM.r, NM.v, NM.h, ← h.rho, ← h.V, ← h.H, c1, c2 a ha, c2 b hb, c3 a ha] <;>
    simp only [PM.wins, PM.win, PM.turn, PM.swap, PM.flip, Function.iterate_succ, Function.iterate_zero, Function.comp, id] <;>
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | (congr 1 <;> first | omega | (congr 1 <;> omega))

/-- Reference density of a translate, read off the limits. -/
def lamOf (T : Aff.Tab) (W lim r gx gy : ℕ) : ℕ := W - (dg T.L (idx r gx gy) - (140737488355328 + lim)) / 16777216

def cellRow (f : ℕ → ℕ) (la i : ℕ) (inn : Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | c :: cs, n => Aff.force (dg c.1 i) fun p => Aff.force (dg c.2 i) fun q =>
    match Nat.ble p 32768 && Nat.ble q 32768 && cond inn (Aff.force (f n) fun v => Nat.beq p (v - la) && Nat.beq q (la - v)) true with
    | true => cellRow f la i inn cs (n + 1)
    | false => false

def cellAll (f : ℕ → ℕ → ℕ) (la i : ℕ) (inn : Bool) : List (List (ℕ × ℕ)) → ℕ → Bool
  | [], _ => true
  | r :: rs, n => match Nat.beq r.length 7 && cellRow (fun m => f m n) la i inn r 0 with
    | true => cellAll f la i inn rs (n + 1)
    | false => false

def entA1 (T : Aff.Tab) (N : NM) (W lim r a b i : ℕ) : Bool :=
  Nat.beq (dg T.G i) 140737488355328 && Nat.ble 140737488355328 (dg T.L i) && Nat.ble (dg T.L i) 211106232532992 &&
  Nat.beq (dg T.WV i) (N.v r (a + 1) b) && Nat.ble (dg T.WV i) 16384 && Nat.beq (dg T.WH i) (N.h r (b + 1) a) && Nat.ble (dg T.WH i) 16384 &&
  Nat.beq (dg T.CV i) (cond (Nat.ble 1 b) (dg T.CV (i - 1) + 4194304 * N.v r (a + 1) (b - 1)) 0) && Nat.ble (dg T.CV i) 1099511627776 &&
  Nat.beq (dg T.CH i) (cond (Nat.ble 1 a) (dg T.CH (i - 40) + 4194304 * N.h r (b + 1) (a - 1)) 0) && Nat.ble (dg T.CH i) 1099511627776 &&
  Aff.force (W - (dg T.L i - (140737488355328 + lim)) / 16777216) fun la =>
  cond (Nat.ble a 25 && Nat.ble b 25) (Nat.beq (dg T.L i) (140737488355328 + (lim + (W - la) * 16777216)) && Nat.ble la W) true &&
  cellAll (fun m n => N.r r (a + 1 + m) (b + 1 + n)) la i (Nat.ble a 25 && Nat.ble b 25) T.cells 0

def entA (T : Aff.Tab) (N : NM) (W lim i : ℕ) : Bool := Nat.ble 5760 i ||
  (Aff.force i fun i => Aff.force (i / 1440) fun r => Aff.force (i % 1440 / 40) fun a => Aff.force (i % 40) fun b => entA1 T N W lim r a b i)

def sizeA (T : Aff.Tab) : Bool :=
  Nat.ble (T.G + 1) (2 ^ (48 * 5760)) && Nat.ble (T.L + 1) (2 ^ (48 * 5760)) && Nat.ble (T.CV + 1) (2 ^ (48 * 5760)) &&
  Nat.ble (T.CH + 1) (2 ^ (48 * 5760)) && Nat.ble (T.WV + 1) (2 ^ (48 * 5760)) && Nat.ble (T.WH + 1) (2 ^ (48 * 5760)) &&
  Nat.beq T.cells.length 7 && T.cells.all fun r => r.all fun c => Nat.ble (c.1 + 1) (2 ^ (48 * 5760)) && Nat.ble (c.2 + 1) (2 ^ (48 * 5760))

theorem cellRow_spec {f : ℕ → ℕ} {la i : ℕ} {inn : Bool} : ∀ (cs : List (ℕ × ℕ)) (n : ℕ), cellRow f la i inn cs n = true →
    ∀ m, m < cs.length → dig (cs.getD m (0, 0)).1 i ≤ 32768 ∧ dig (cs.getD m (0, 0)).2 i ≤ 32768 ∧
      (inn = true → dig (cs.getD m (0, 0)).1 i = f (n + m) - la ∧ dig (cs.getD m (0, 0)).2 i = la - f (n + m))
  | [], _, _, m, hm => absurd hm (Nat.not_lt_zero _)
  | c :: cs, n, h, m, hm => by
    rw [cellRow, aforce_eq, aforce_eq] at h
    split at h
    · rename_i g
      rw [Bool.and_eq_true, Bool.and_eq_true] at g
      obtain ⟨⟨g1, g2⟩, g3⟩ := g
      rw [dg_eq] at g1 g2
      cases m with
      | zero =>
        refine ⟨Nat.le_of_ble_eq_true g1, Nat.le_of_ble_eq_true g2, fun hi => ?_⟩
        rw [hi, Bool.cond_true, aforce_eq, Bool.and_eq_true, dg_eq, dg_eq] at g3
        exact ⟨Nat.eq_of_beq_eq_true g3.1, Nat.eq_of_beq_eq_true g3.2⟩
      | succ m =>
        have := cellRow_spec cs (n + 1) h m (by simpa using hm)
        rw [show n + 1 + m = n + (m + 1) by ring] at this
        simpa using this
    · exact Bool.noConfusion h

theorem cellAll_spec {f : ℕ → ℕ → ℕ} {la i : ℕ} {inn : Bool} : ∀ (rs : List (List (ℕ × ℕ))) (n : ℕ), cellAll f la i inn rs n = true →
    ∀ j, j < rs.length → (rs.getD j []).length = 7 ∧ ∀ m, m < 7 → dig ((rs.getD j []).getD m (0, 0)).1 i ≤ 32768 ∧ dig ((rs.getD j []).getD m (0, 0)).2 i ≤ 32768 ∧
      (inn = true → dig ((rs.getD j []).getD m (0, 0)).1 i = f m (n + j) - la ∧ dig ((rs.getD j []).getD m (0, 0)).2 i = la - f m (n + j))
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | r :: rs, n, h, j, hj => by
    rw [cellAll] at h
    split at h
    · rename_i g
      rw [Bool.and_eq_true] at g
      have g1 := Nat.eq_of_beq_eq_true g.1
      cases j with
      | zero =>
        refine ⟨by simpa using g1, fun m hm => ?_⟩
        have := cellRow_spec r 0 g.2 m (by omega)
        simpa using this
      | succ j =>
        have := cellAll_spec rs (n + 1) h j (by simpa using hj)
        rw [show n + 1 + j = n + (j + 1) by ring] at this
        simpa using this
    · exact Bool.noConfusion h

theorem pack_aff {T : Aff.Tab} {N : NM} {E : PM} {W lim : ℕ} (hN : N.Rep E) (hs : sizeA T = true) (h : allFrom (entA T N W lim) 13 0 = true) :
    PackAff T E.wins W lim (lamOf T W lim) := by
  have at' : ∀ r < 4, ∀ a < 36, ∀ b < 40, entA1 T N W lim r a b (idx r a b) = true := by
    intro r hr a ha b hb
    have hi : idx r a b < 5760 := by unfold idx; omega
    have k := allFrom_spec _ _ _ h (idx r a b) (Nat.zero_le _) (by norm_num; omega)
    rw [entA, Bool.or_eq_true, aforce_eq, aforce_eq, aforce_eq, aforce_eq] at k
    rcases k with k | k
    · have := Nat.le_of_ble_eq_true k; omega
    · rw [show idx r a b / 1440 = r by unfold idx; omega, show idx r a b % 1440 / 40 = a by unfold idx; omega, show idx r a b % 40 = b by unfold idx; omega] at k
      exact k
  simp only [sizeA, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩ := hs
  have s7 : T.cells.length = 7 := Nat.eq_of_beq_eq_true s7
  -- the facts at one digit
  have fac : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.G (idx r a b) = 2 ^ 47 ∧ (2 ^ 47 ≤ dig T.L (idx r a b) ∧ dig T.L (idx r a b) ≤ 2 ^ 47 + 2 ^ 46) ∧
      dig T.WV (idx r a b) = N.v r (a + 1) b ∧ dig T.WV (idx r a b) ≤ 16384 ∧ dig T.WH (idx r a b) = N.h r (b + 1) a ∧ dig T.WH (idx r a b) ≤ 16384 ∧
      dig T.CV (idx r a b) = (if 1 ≤ b then dig T.CV (idx r a b - 1) + 4194304 * N.v r (a + 1) (b - 1) else 0) ∧ dig T.CV (idx r a b) ≤ 2 ^ 40 ∧
      dig T.CH (idx r a b) = (if 1 ≤ a then dig T.CH (idx r a b - 40) + 4194304 * N.h r (b + 1) (a - 1) else 0) ∧ dig T.CH (idx r a b) ≤ 2 ^ 40 ∧
      (a ≤ 25 ∧ b ≤ 25 → dig T.L (idx r a b) = 2 ^ 47 + (lim + (W - lamOf T W lim r a b) * 16777216) ∧ lamOf T W lim r a b ≤ W) ∧
      ∀ j < 7, ∀ m < 7, dig ((T.cells.getD j []).getD m (0, 0)).1 (idx r a b) ≤ 32768 ∧ dig ((T.cells.getD j []).getD m (0, 0)).2 (idx r a b) ≤ 32768 ∧
        (a ≤ 25 ∧ b ≤ 25 → dig ((T.cells.getD j []).getD m (0, 0)).1 (idx r a b) = N.r r (a + 1 + m) (b + 1 + j) - lamOf T W lim r a b ∧
          dig ((T.cells.getD j []).getD m (0, 0)).2 (idx r a b) = lamOf T W lim r a b - N.r r (a + 1 + m) (b + 1 + j)) := by
    intro r hr a ha b hb
    have k := at' r hr a ha b hb
    rw [entA1, aforce_eq] at k
    have ela : W - (dg T.L (idx r a b) - (140737488355328 + lim)) / 16777216 = lamOf T W lim r a b := rfl
    rw [ela] at k
    simp only [Bool.and_eq_true] at k
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12, k13⟩ := k
    simp only [dg_eq, cond_ble] at k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
    have k1 := Nat.eq_of_beq_eq_true k1
    have k2 := Nat.le_of_ble_eq_true k2
    have k3 := Nat.le_of_ble_eq_true k3
    have k4 := Nat.eq_of_beq_eq_true k4
    have k5 := Nat.le_of_ble_eq_true k5
    have k6 := Nat.eq_of_beq_eq_true k6
    have k7 := Nat.le_of_ble_eq_true k7
    have k8 := Nat.eq_of_beq_eq_true k8
    have k9 := Nat.le_of_ble_eq_true k9
    have k10 := Nat.eq_of_beq_eq_true k10
    have k11 := Nat.le_of_ble_eq_true k11
    refine ⟨k1.trans (by norm_num), ⟨le_trans (by norm_num) k2, k3.trans (by norm_num)⟩, k4, k5, k6, k7, k8, k9.trans (by norm_num), k10, k11.trans (by norm_num), ?_, ?_⟩
    · rintro ⟨g1, g2⟩
      rw [Nat.ble_eq_true_of_le g1, Nat.ble_eq_true_of_le g2, Bool.and_true, Bool.cond_true, Bool.and_eq_true] at k12
      exact ⟨(Nat.eq_of_beq_eq_true k12.1).trans (by norm_num), Nat.le_of_ble_eq_true k12.2⟩
    · intro j hj m hm
      obtain ⟨_, q⟩ := cellAll_spec _ _ k13 j (by omega)
      obtain ⟨q1, q2, q3⟩ := q m hm
      refine ⟨q1, q2, fun ⟨g1, g2⟩ => ?_⟩
      have := q3 (by rw [Nat.ble_eq_true_of_le g1, Nat.ble_eq_true_of_le g2]; rfl)
      rwa [zero_add] at this
  have split : ∀ i < 5760, ∃ r < 4, ∃ a < 36, ∃ b < 40, i = idx r a b := fun i hi =>
    ⟨i / 1440, by omega, i % 1440 / 40, by omega, i % 40, by omega, by unfold idx; omega⟩
  have big : ∀ X : ℕ, Nat.ble (X + 1) (2 ^ (48 * 5760)) = true → ∀ i, 5760 ≤ i → dig X i = 0 := fun X hX i hi => dig_big hX hi
  have w : ∀ {r a b : ℕ}, r < 4 → a ≤ 40 → b ≤ 40 → _ := fun {r a b} hr ha hb => NM.wins hN (r := r) (a := a) (b := b) hr ha hb
  have cells : CellsOK T.cells := by
    refine ⟨s7, fun row hrow => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
    have ej : T.cells.getD j [] = T.cells[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have l7 : T.cells[j].length = 7 := by
      have k := at' 0 (by norm_num) 0 (by norm_num) 0 (by norm_num)
      rw [entA1, aforce_eq] at k
      simp only [Bool.and_eq_true] at k
      have := (cellAll_spec _ _ k.2.2 j hj).1
      rwa [ej] at this
    refine ⟨l7, fun c hc => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
    have em : (T.cells[j]).getD m (0, 0) = T.cells[j][m] := by simp [List.getD_eq_getElem?_getD, hm]
    have z := s8 _ hrow _ hc
    intro i
    by_cases hi : i < 5760
    · obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := split i hi
      obtain ⟨q1, q2, _⟩ := (fac r hr a ha b hb).2.2.2.2.2.2.2.2.2.2.2 j (by omega) m (by omega)
      rw [ej, em] at q1 q2
      exact ⟨q1, q2, fun g => absurd hi (by omega)⟩
    · rw [big _ z.1 i (by omega), big _ z.2 i (by omega)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cells, ?_⟩
  · intro r hr a ha b hb
    rw [(w hr (by omega) (by omega)).2.1]; exact (fac r hr a ha b hb).2.2.1
  · intro r hr a ha b hb
    induction b with
    | zero => rw [(fac r hr a ha 0 hb).2.2.2.2.2.2.1]; simp
    | succ b ih =>
      rw [(fac r hr a ha (b + 1) hb).2.2.2.2.2.2.1, ite_eq_left (by omega), show idx r a (b + 1) - 1 = idx r a b by unfold idx; omega, ih (by omega),
        Finset.sum_range_succ, (w hr (by omega) (by omega)).2.1, Nat.add_sub_cancel, mul_add]
  · intro r hr a ha b hb
    rw [(w hr (by omega) (by omega)).2.2]; exact (fac r hr a ha b hb).2.2.2.2.1
  · intro r hr a ha b hb
    induction a with
    | zero => rw [(fac r hr 0 ha b hb).2.2.2.2.2.2.2.2.1]; simp
    | succ a ih =>
      rw [(fac r hr (a + 1) ha b hb).2.2.2.2.2.2.2.2.1, ite_eq_left (by omega), show idx r (a + 1) b - 40 = idx r a b by unfold idx; omega, ih (by omega),
        Finset.sum_range_succ, (w hr (by omega) (by omega)).2.2, Nat.add_sub_cancel, mul_add]
  · intro i
    split_ifs with hi
    · obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := split i hi
      exact (fac r hr a ha b hb).1
    · exact big _ s1 i (by omega)
  · intro r hr gx hx gy hy
    obtain ⟨g1, g2⟩ := (fac r hr gx (by omega) gy (by omega)).2.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
    exact ⟨g2, g1⟩
  · intro i
    by_cases hi : i < 5760
    · obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := split i hi
      obtain ⟨g1, g2⟩ := (fac r hr a ha b hb).2.1
      refine ⟨dig T.L (idx r a b) - 2 ^ 47, by omega, ?_⟩
      rw [ite_eq_left hi]; omega
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [ite_eq_right hi]; exact big _ s2 i (by omega)
  · refine ⟨fun m => ?_, fun m => ?_⟩ <;> by_cases hi : m < 5760
    · obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := split m hi
      exact ⟨(fac r hr a ha b hb).2.2.2.2.2.2.2.1, fun g => absurd hi (by omega)⟩
    · rw [big _ s3 m (by omega)]; simp
    · obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := split m hi
      exact ⟨(fac r hr a ha b hb).2.2.2.1, fun g => absurd hi (by omega)⟩
    · rw [big _ s5 m (by omega)]; simp
  · refine ⟨fun m => ?_, fun m => ?_⟩ <;> by_cases hi : m < 5760
    · obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := split m hi
      exact ⟨(fac r hr a ha b hb).2.2.2.2.2.2.2.2.2.1, fun g => absurd hi (by omega)⟩
    · rw [big _ s4 m (by omega)]; simp
    · obtain ⟨r, hr, a, ha, b, hb, rfl⟩ := split m hi
      exact ⟨(fac r hr a ha b hb).2.2.2.2.2.1, fun g => absurd hi (by omega)⟩
    · rw [big _ s6 m (by omega)]; simp
  · intro r hr gx hx gy hy j hj i hi
    obtain ⟨_, _, g⟩ := (fac r hr gx (by omega) gy (by omega)).2.2.2.2.2.2.2.2.2.2.2 j hj i hi
    rw [(w hr (by omega) (by omega)).1]
    exact g ⟨by omega, by omega⟩

end SquareCover.Sound

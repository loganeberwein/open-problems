import SquareCover.Sound.Reduce

/-! One Boolean test for the packed tables, and gluing of the kernel theorems. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- `f i` for all `i ∈ [b, b + 2 ^ d)`. -/
def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, b => f b
  | d + 1, b => Lines.force b fun b => match allFrom f d b with
    | true => allFrom f d (b + 2 ^ d)
    | false => false

theorem allFrom_spec (f : ℕ → Bool) : ∀ d b, allFrom f d b = true → ∀ i, b ≤ i → i < b + 2 ^ d → f i = true
  | 0, b, h, i, h1, h2 => by
    obtain rfl : i = b := by simp at h2; omega
    exact h
  | d + 1, b, h, i, h1, h2 => by
    rw [allFrom, force_eq] at h
    cases hb : allFrom f d b
    · rw [hb] at h; exact Bool.noConfusion h
    · rw [hb] at h
      rw [pow_succ] at h2
      rcases lt_or_ge i (b + 2 ^ d) with c | c
      · exact allFrom_spec f d b hb i h1 c
      · exact allFrom_spec f d _ h i c (by omega)

/-- `dig`, by a shift. -/
def dg (X i : ℕ) : ℕ := Nat.mod (Nat.shiftRight X (48 * i)) 281474976710656

theorem dg_eq (X i : ℕ) : dg X i = dig X i := by
  rw [dg, dig, show Nat.shiftRight X (48 * i) = X >>> (48 * i) from rfl, Nat.shiftRight_eq_div_pow]; rfl

/-- The table is read off the packed number itself. -/
def tabV (T : Lines.Tab) (n β a b : ℕ) : ℕ := cond (Nat.ble a n && Nat.ble (b + 1) n) (dg T.WV ((β + a + 8) * 56 + b + 8)) 0

theorem tabV_zero {T : Lines.Tab} {n β a b : ℕ} (h : n < a ∨ n ≤ b) : tabV T n β a b = 0 := by
  rw [tabV]
  cases h1 : Nat.ble a n
  · rfl
  · cases h2 : Nat.ble (b + 1) n
    · rfl
    · have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; omega

/-- Test of the digits `i < N`. -/
def digOK (T : Lines.Tab) (N i : ℕ) : Bool := Lines.force i fun i =>
  Nat.ble N i || (Nat.beq (dg T.G i) 140737488355328 && Nat.ble 140737488355328 (dg T.L i) && Nat.ble (dg T.L i) 211106232532992 &&
    Nat.ble (dg T.CV i) 1099511627776 && Nat.ble (dg T.CH i) 1099511627776 && Nat.ble (dg T.WV i + 1) 32768 && Nat.ble (dg T.WH i + 1) 32768)

/-- Test of the entries of one block at line `a`, position `b` (both shifted by 8); `i = 56 (β + a) + b`. -/
def entOK1 (T : Lines.Tab) (n β lim a b i : ℕ) : Bool :=
  Nat.ble (n + 17) a ||
  (Nat.beq (dg T.L i) (140737488355328 + lim) &&
   Nat.beq (dg T.WV i) (cond (Nat.ble 8 a && Nat.ble 8 b) (tabV T n β (a - 8) (b - 8)) 0) &&
   Nat.beq (dg T.WH i) (cond (Nat.ble 8 a && Nat.ble 8 b) (tabV T n β (b - 8) (a - 8)) 0) &&
   Nat.beq (dg T.CV i) (cond (Nat.ble b 8 || Nat.ble (a + 1) 8) 0 (dg T.CV (i - 1) + 4194304 * tabV T n β (a - 8) (b - 9))) &&
   Nat.beq (dg T.CH i) (cond (Nat.ble a 8 || Nat.ble (b + 1) 8) 0 (dg T.CH (i - 56) + 4194304 * tabV T n β (b - 8) (a - 9))) &&
   -- symmetry
   (cond (Nat.ble a n && Nat.ble (b + 1) n)
     (Nat.beq (tabV T n β (n - a) b) (tabV T n β a b) && Nat.beq (tabV T n β a (n - 1 - b)) (tabV T n β a b)) true))
def entOK (T : Lines.Tab) (n β lim i : ℕ) : Bool :=
  Lines.force (i / 56) fun a => Lines.force (i % 56) fun b => Lines.force (β * 56 + i) fun j => entOK1 T n β lim a b j

def sizeOK (T : Lines.Tab) (N : ℕ) : Bool :=
  Nat.ble (T.G + 1) (2 ^ (48 * N)) && Nat.ble (T.L + 1) (2 ^ (48 * N)) && Nat.ble (T.CV + 1) (2 ^ (48 * N)) &&
  Nat.ble (T.CH + 1) (2 ^ (48 * N)) && Nat.ble (T.WV + 1) (2 ^ (48 * N)) && Nat.ble (T.WH + 1) (2 ^ (48 * N))

theorem cond_and {a b c d : ℕ} {α : Type} (x y : α) : cond (Nat.ble a b && Nat.ble c d) x y = if a ≤ b ∧ c ≤ d then x else y := by
  rcases le_or_gt a b with h1 | h1 <;> rcases le_or_gt c d with h2 | h2
  · rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, ite_eq_left ⟨h1, h2⟩]; rfl
  · rw [Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (not_le.2 h2), Bool.and_false, ite_eq_right (by omega)]; rfl
  · rw [Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (not_le.2 h1), Bool.false_and, ite_eq_right (by omega)]; rfl
  · rw [Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (not_le.2 h1), Bool.false_and, ite_eq_right (by omega)]; rfl

theorem cond_ble {a b : ℕ} {α : Type} {x y : α} : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  rcases le_or_gt a b with h | h
  · rw [cond_ble_pos h, ite_eq_left h]
  · rw [cond_ble_neg h, ite_eq_right (by omega)]

theorem cond_or {a b c d : ℕ} {α : Type} (x y : α) : cond (Nat.ble a b || Nat.ble c d) x y = if a ≤ b ∨ c ≤ d then x else y := by
  rcases le_or_gt a b with h1 | h1
  · rw [Nat.ble_eq_true_of_le h1, ite_eq_left (.inl h1)]; rfl
  · rw [Bool.eq_false_iff.2 fun hh => absurd (Nat.le_of_ble_eq_true hh) (not_le.2 h1), Bool.false_or, cond_ble]
    split_ifs <;> first | rfl | omega

theorem ent_at {T : Lines.Tab} {n β lim a b : ℕ} (hn : n ≤ 36) (h : allFrom (entOK T n β lim) 12 0 = true) (ha : a < n + 17) (hb : b < 56) :
    entOK1 T n β lim a b (β * 56 + (56 * a + b)) = true := by
  have k := allFrom_spec _ _ _ h (56 * a + b) (Nat.zero_le _) (by norm_num; omega)
  rw [entOK, force_eq, force_eq, force_eq, show (56 * a + b) / 56 = a by omega, show (56 * a + b) % 56 = b by omega] at k
  exact k

theorem dig_big {X N : ℕ} (h : Nat.ble (X + 1) (2 ^ (48 * N)) = true) {i : ℕ} (hi : N ≤ i) : dig X i = 0 := by
  have h := Nat.le_of_ble_eq_true h
  rw [dig, Nat.div_eq_of_lt, Nat.zero_mod]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem table_ok {T : Lines.Tab} {n β lim : ℕ} (hn : n ≤ 36) (h : allFrom (entOK T n β lim) 12 0 = true) : TableOK (tabV T n β) n := by
  have key : ∀ a ≤ n, ∀ b < n, tabV T n β (n - a) b = tabV T n β a b ∧ tabV T n β a (n - 1 - b) = tabV T n β a b := by
    intro a ha b hb
    have k := ent_at hn h (show a < n + 17 by omega) (show b < 56 by omega)
    rw [entOK1, Bool.or_eq_true] at k
    rcases k with k | k
    · have := Nat.le_of_ble_eq_true k; omega
    · rw [Bool.and_eq_true] at k
      have k := k.2
      rw [cond_and, ite_eq_left ⟨ha, hb⟩, Bool.and_eq_true] at k
      exact ⟨Nat.eq_of_beq_eq_true k.1, Nat.eq_of_beq_eq_true k.2⟩
  constructor
  · exact fun a b hh => tabV_zero hh
  · intro a ha b
    by_cases hb : b < n
    · exact (key a ha b hb).1
    · rw [tabV_zero (by omega), tabV_zero (by omega)]
  · intro a b hb
    by_cases ha : a ≤ n
    · exact (key a ha b hb).2
    · rw [tabV_zero (by omega), tabV_zero (by omega)]

theorem pack_ok {T : Lines.Tab} {n β N lim : ℕ} (hn : n ≤ 36) (hN : (β + n + 17) * 56 ≤ N) (hN' : N ≤ 2 ^ 14) (hs : sizeOK T N = true)
    (hd : allFrom (digOK T N) 14 0 = true) (h : allFrom (entOK T n β lim) 12 0 = true) : PackOK T (tabV T n β) n β N lim := by
  rw [sizeOK, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := hs
  have D : ∀ i < N, dig T.G i = 2 ^ 47 ∧ 2 ^ 47 ≤ dig T.L i ∧ dig T.L i ≤ 2 ^ 47 + 2 ^ 46 ∧ dig T.CV i ≤ 2 ^ 40 ∧ dig T.CH i ≤ 2 ^ 40 ∧
      dig T.WV i < 2 ^ 15 ∧ dig T.WH i < 2 ^ 15 := by
    intro i hi
    have k := allFrom_spec _ _ _ hd i (Nat.zero_le _) (by rw [zero_add]; omega)
    rw [digOK, force_eq, Bool.or_eq_true] at k
    rcases k with k | k
    · exact absurd (Nat.le_of_ble_eq_true k) (by omega)
    · simp only [Bool.and_eq_true, dg_eq] at k
      obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := k
      exact ⟨Nat.eq_of_beq_eq_true k1, Nat.le_of_ble_eq_true k2, Nat.le_of_ble_eq_true k3, Nat.le_of_ble_eq_true k4,
        Nat.le_of_ble_eq_true k5, Nat.le_of_ble_eq_true k6, Nat.le_of_ble_eq_true k7⟩
  have E : ∀ a < n + 17, ∀ b < 56, dig T.L ((β + a) * 56 + b) = 2 ^ 47 + lim ∧
      dig T.WV ((β + a) * 56 + b) = (if 8 ≤ a ∧ 8 ≤ b then tabV T n β (a - 8) (b - 8) else 0) ∧
      dig T.WH ((β + a) * 56 + b) = (if 8 ≤ a ∧ 8 ≤ b then tabV T n β (b - 8) (a - 8) else 0) ∧
      ((b ≤ 8 ∨ a < 8) → dig T.CV ((β + a) * 56 + b) = 0) ∧
      (8 < b → 8 ≤ a → dig T.CV ((β + a) * 56 + b) = dig T.CV ((β + a) * 56 + (b - 1)) + 4194304 * tabV T n β (a - 8) (b - 9)) ∧
      ((a ≤ 8 ∨ b < 8) → dig T.CH ((β + a) * 56 + b) = 0) ∧
      (8 < a → 8 ≤ b → dig T.CH ((β + a) * 56 + b) = dig T.CH ((β + (a - 1)) * 56 + b) + 4194304 * tabV T n β (b - 8) (a - 9)) := by
    intro a ha b hb
    have k := ent_at hn h ha hb
    rw [entOK1, Bool.or_eq_true] at k
    rcases k with k | k
    · have := Nat.le_of_ble_eq_true k; omega
    · simp only [Bool.and_eq_true, cond_and, cond_or, dg_eq] at k
      obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, _⟩ := k
      have e : β * 56 + (56 * a + b) = (β + a) * 56 + b := by ring
      rw [e] at k1 k2 k3 k4 k5
      refine ⟨Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, Nat.eq_of_beq_eq_true k3, ?_, ?_, ?_, ?_⟩
      · intro hh; have k4 := Nat.eq_of_beq_eq_true k4; rw [ite_eq_left (by omega)] at k4; exact k4
      · intro h1 h2; have k4 := Nat.eq_of_beq_eq_true k4; rw [ite_eq_right (by omega)] at k4
        rw [k4]; congr 2; omega
      · intro hh; have k5 := Nat.eq_of_beq_eq_true k5; rw [ite_eq_left (by omega)] at k5; exact k5
      · intro h1 h2; have k5 := Nat.eq_of_beq_eq_true k5; rw [ite_eq_right (by omega)] at k5
        rw [k5]; congr 2; obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [Nat.add_sub_cancel]; omega
  refine ⟨⟨hN, hn⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; split_ifs with c
    · exact (D i c).1
    · exact dig_big s1 (by omega)
  · exact fun a ha b hb => (E a ha b hb).1
  · intro i
    by_cases c : i < N
    · obtain ⟨_, d1, d2, _⟩ := D i c
      exact ⟨dig T.L i - 2 ^ 47, by omega, by rw [ite_eq_left c]; omega⟩
    · exact ⟨0, by norm_num, by rw [ite_eq_right c]; exact dig_big s2 (by omega)⟩
  · intro i
    by_cases c : i < N
    · exact (D i c).2.2.2
    · rw [dig_big s3 (not_lt.1 c), dig_big s4 (not_lt.1 c), dig_big s5 (not_lt.1 c), dig_big s6 (not_lt.1 c)]; norm_num
  · exact fun i hi => ⟨dig_big s3 hi, dig_big s4 hi, dig_big s5 hi, dig_big s6 hi⟩
  · exact fun a ha b hb => (E a ha b hb).2.1
  · intro a ha b
    induction b with
    | zero => intro hb; rw [(E a ha 0 hb).2.2.2.1 (.inl (by omega))]; simp
    | succ b ih =>
      intro hb
      obtain ⟨_, _, _, E1, E2, _⟩ := E a ha (b + 1) hb
      by_cases c : b + 1 ≤ 8 ∨ a < 8
      · rw [E1 c]; split_ifs
        · rw [Nat.sub_eq_zero_of_le (by omega)]; simp
        · rfl
      · rw [E2 (by omega) (by omega), Nat.add_sub_cancel, ih (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          show b + 1 - 8 = (b - 8) + 1 by omega, Finset.sum_range_succ, show b + 1 - 9 = b - 8 by omega]; ring
  · exact fun a ha b hb => (E a ha b hb).2.2.1
  · intro a
    induction a with
    | zero => intro ha b hb; rw [(E 0 ha b hb).2.2.2.2.2.1 (.inl (by omega))]; simp
    | succ a ih =>
      intro ha b hb
      obtain ⟨_, _, _, _, _, E1, E2⟩ := E (a + 1) ha b hb
      by_cases c : a + 1 ≤ 8 ∨ b < 8
      · rw [E1 c]; split_ifs
        · rw [Nat.sub_eq_zero_of_le (by omega)]; simp
        · rfl
      · rw [E2 (by omega) (by omega), Nat.add_sub_cancel, ih (by omega) b hb, ite_eq_left (by omega), ite_eq_left (by omega),
          show a + 1 - 8 = (a - 8) + 1 by omega, Finset.sum_range_succ, show a + 1 - 9 = a - 8 by omega]; ring

/-! ### Gluing -/

/-- All that a block of tables must satisfy. -/
structure Blk (T : Lines.Tab) (n β N lim W e : ℕ) : Prop where
  tab : TableOK (tabV T n β) n
  pack : PackOK T (tabV T n β) n β N lim
  pos : 0 < W
  lim : lim * 1000000 ≤ W * (1000000 + e) * 16777216

variable {T : Lines.Tab} {n β N lim W e : ℕ}

/-- The bound on a box `(centre, half widths)`. -/
def Reg (T : Lines.Tab) (n β W e x y t dx dy dt : ℕ) : Prop :=
  ∀ X Y τ, In x dx X → In y dy Y → In t dt τ → Good (lineMeasure (tabV T n β) n W) (e / 1000000) n X Y τ

/-- The bound on a box of small tilts. -/
def Reg3 (T : Lines.Tab) (n β W e : ℕ) (kx ky : Bool) (xa xb ya yb ta tb : ℕ) : Prop :=
  ∀ X Y τ : ℝ, X ∈ Icc (xa : ℝ) xb → Y ∈ Icc (ya : ℝ) yb → τ ∈ Icc (ta : ℝ) tb → Mid kx X τ → Mid ky Y τ →
    Good (lineMeasure (tabV T n β) n W) (e / 1000000) n (scaled kx X τ) (scaled ky Y τ) τ

theorem Blk.reg (B : Blk T n β N lim W e) {f x y t dx dy dt c : ℕ} {k : ℕ → Bool} (h : Lines.run T f x y t dx dy dt c k = true)
    (hh : dx ≤ x ∧ dy ≤ y ∧ dt ≤ t ∧ dx ≤ 1048576 ∧ dy ≤ 1048576 ∧ dt ≤ 4096 ∧ x + dx ≤ 2097152 ∧ y + dy ≤ 2097152 ∧ t + dt ≤ 442368 ∧
      65536 + dt ≤ t) : Reg T n β W e x y t dx dy dt := by
  obtain ⟨h1, h2, h3, m1, m2, m3, e1, e2, e3, e4⟩ := hh
  exact (lemma6_run T _ 1048576 1048576 4096 2097152 2097152 442368 65536
    (fun _ _ _ _ _ _ a1 a2 a3 b1 b2 b3 c1 c2 c3 c4 hb => boxOK_sound B.tab B.pack B.pos B.lim a1 a2 a3 b1 b2 b3 c1 c2 c3 (by omega) hb)
    f x y t dx dy dt c k h1 h2 h3 m1 m2 m3 e1 e2 e3 e4 h).1

theorem Blk.reg3 (B : Blk T n β N lim W e) {kx ky : Bool} {f xa xb ya yb ta tb c : ℕ} {k : ℕ → Bool}
    (h : Lines.run3 T kx ky f xa xb ya yb ta tb c k = true)
    (hh : xa ≤ xb ∧ ya ≤ yb ∧ ta ≤ tb ∧ xb ≤ cond kx 9437184 4194304 ∧ yb ≤ cond ky 9437184 4194304 ∧ tb ≤ 65536) :
    Reg3 T n β W e kx ky xa xb ya yb ta tb := by
  obtain ⟨h1, h2, h3, hx, hy, ht⟩ := hh
  exact (lemma6_run3 T kx ky (fun X Y τ => Mid kx X τ → Mid ky Y τ →
      Good (lineMeasure (tabV T n β) n W) (e / 1000000) n (scaled kx X τ) (scaled ky Y τ) τ)
    _ _ _ (fun _ _ _ _ _ _ a1 a2 a3 hb => box3OK_sound B.tab B.pack B.pos B.lim kx ky a1 a2 a3 hb) f xa xb ya yb ta tb c k h1 h2 h3 hx hy ht h).1

theorem in_glue {a b t h : ℕ} {X : ℝ} (hh : a + h = t ∧ t + h = b) (H : In t (2 * h) X) : In a h X ∨ In b h X := by
  obtain ⟨rfl, rfl⟩ := hh
  unfold In at *
  push_cast at *
  rcases le_total X (a + h) with c | c
  · exact .inl ⟨by linarith [H.1], c⟩
  · exact .inr ⟨by linarith, by linarith [H.2]⟩

theorem Reg.t {x y a b t dx dy h dt : ℕ} (A : Reg T n β W e x y a dx dy h) (B : Reg T n β W e x y b dx dy h)
    (hh : a + h = t ∧ t + h = b ∧ dt = 2 * h) : Reg T n β W e x y t dx dy dt := by
  obtain ⟨g1, g2, rfl⟩ := hh
  exact fun X Y τ h1 h2 h3 => (in_glue ⟨g1, g2⟩ h3).elim (A X Y τ h1 h2) (B X Y τ h1 h2)
theorem Reg.x {x a b y t dx dy dt h : ℕ} (A : Reg T n β W e a y t h dy dt) (B : Reg T n β W e b y t h dy dt)
    (hh : a + h = x ∧ x + h = b ∧ dx = 2 * h) : Reg T n β W e x y t dx dy dt := by
  obtain ⟨g1, g2, rfl⟩ := hh
  exact fun X Y τ h1 h2 h3 => (in_glue ⟨g1, g2⟩ h1).elim (fun q => A X Y τ q h2 h3) (fun q => B X Y τ q h2 h3)
theorem Reg.y {x a b y t dx dy dt h : ℕ} (A : Reg T n β W e x a t dx h dt) (B : Reg T n β W e x b t dx h dt)
    (hh : a + h = y ∧ y + h = b ∧ dy = 2 * h) : Reg T n β W e x y t dx dy dt := by
  obtain ⟨g1, g2, rfl⟩ := hh
  exact fun X Y τ h1 h2 h3 => (in_glue ⟨g1, g2⟩ h2).elim (fun q => A X Y τ h1 q h3) (fun q => B X Y τ h1 q h3)

theorem icc_glue {a m b : ℕ} {X : ℝ} (H : X ∈ Icc (a : ℝ) b) : X ∈ Icc (a : ℝ) m ∨ X ∈ Icc (m : ℝ) b :=
  (le_total X m).elim (fun c => .inl ⟨H.1, c⟩) (fun c => .inr ⟨c, H.2⟩)

variable {kx ky : Bool} {xa xb ya yb ta tb m : ℕ}
theorem Reg3.t (A : Reg3 T n β W e kx ky xa xb ya yb ta m) (B : Reg3 T n β W e kx ky xa xb ya yb m tb) :
    Reg3 T n β W e kx ky xa xb ya yb ta tb := fun X Y τ h1 h2 h3 =>
  (icc_glue h3).elim (A X Y τ h1 h2) (B X Y τ h1 h2)
theorem Reg3.x (A : Reg3 T n β W e kx ky xa m ya yb ta tb) (B : Reg3 T n β W e kx ky m xb ya yb ta tb) :
    Reg3 T n β W e kx ky xa xb ya yb ta tb := fun X Y τ h1 h2 h3 =>
  (icc_glue h1).elim (fun q => A X Y τ q h2 h3) (fun q => B X Y τ q h2 h3)
theorem Reg3.y (A : Reg3 T n β W e kx ky xa xb ya m ta tb) (B : Reg3 T n β W e kx ky xa xb m yb ta tb) :
    Reg3 T n β W e kx ky xa xb ya yb ta tb := fun X Y τ h1 h2 h3 =>
  (icc_glue h2).elim (fun q => A X Y τ h1 q h3) (fun q => B X Y τ h1 q h3)

/-- The four families of roots. -/
structure Roots (T : Lines.Tab) (n β W e : ℕ) : Prop where
  r : ∀ m < 46, Reg T n β W e 1048576 1048576 (65536 + (2 * m + 1) * 4096) 1048576 1048576 4096
  s11 : Reg3 T n β W e true true 0 9437184 0 9437184 0 65536
  s10 : Reg3 T n β W e true false 0 9437184 0 4194304 0 65536
  s00 : Reg3 T n β W e false false 0 2097152 0 2097152 0 65536

theorem lineMeasure_outside {V : ℕ → ℕ → ℕ} {n W : ℕ} : lineMeasure V n W (SquareCover.box ((n : ℝ) / 4))ᶜ = 0 := by
  rw [lineMeasure_apply]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have ha := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb := Finset.mem_range.1 hb
  rw [segV_apply a b (measBox _).compl, segH_apply a b (measBox _).compl]
  have e1 : ({y : ℝ | ((a : ℝ) / 4, y) ∈ (SquareCover.box ((n : ℝ) / 4))ᶜ} ∩ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro y ⟨h1, h2⟩; exact h1 (mem_quarter ha hb h2)
  have e2 : ({x : ℝ | (x, (a : ℝ) / 4) ∈ (SquareCover.box ((n : ℝ) / 4))ᶜ} ∩ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro y ⟨h1, h2⟩; exact h1 (mem_quarter ha hb h2).symm
  rw [e1, e2]; simp

/-- From the roots to all squares. -/
theorem squares_of_roots (B : Blk T n β N lim W e) (R : Roots T n β W e) (z : ℝ × ℝ) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    lineMeasure (tabV T n β) n W (openSq 1 z c s) ≤ 1 + e / 1000000 := by
  refine lemma7 _ n _ (lineMeasure_sym B.tab) lineMeasure_outside ?_ ?_ ?_ ?_ z c s h
  · intro X Y τ hX hY hτ
    obtain ⟨m, hm, h1, h2⟩ : ∃ m : ℕ, m < 46 ∧ (65536 + 8192 * m : ℝ) ≤ τ ∧ τ ≤ 65536 + 8192 * (m + 1) := by
      rcases hτ.2.eq_or_lt with c | c
      · exact ⟨45, by norm_num, by rw [c]; norm_num, by rw [c]; norm_num⟩
      · have h0 : 0 ≤ (τ - 65536) / 8192 := by have := hτ.1; apply div_nonneg <;> linarith
        have a := Nat.floor_le h0
        have b := Nat.lt_floor_add_one ((τ - 65536) / 8192)
        rw [le_div_iff₀ (by norm_num)] at a
        rw [div_lt_iff₀ (by norm_num)] at b
        refine ⟨⌊(τ - 65536) / 8192⌋₊, ?_, by linarith, by linarith⟩
        rw [Nat.floor_lt h0, div_lt_iff₀ (by norm_num)]; push_cast; linarith
    refine R.r m hm X Y τ ?_ ?_ ?_ <;> unfold In <;> push_cast
    · constructor <;> linarith [hX.1, hX.2]
    · constructor <;> linarith [hY.1, hY.2]
    · constructor <;> linarith
  · intro u v τ hu hv hτ
    exact R.s11 u v τ (by simpa using hu) (by simpa using hv) (by simpa using ⟨hτ.1, hτ.2.trans (by norm_num)⟩) (.inl rfl) (.inl rfl)
  · intro u Y τ hu hY hτ hm
    exact R.s10 u Y τ (by simpa using hu) (by simpa using ⟨hY.1, hY.2.trans (by norm_num)⟩) (by simpa using ⟨hτ.1, hτ.2.trans (by norm_num)⟩) (.inl rfl) hm
  · intro X Y τ hX hY hτ h1 h2
    exact R.s00 X Y τ (by simpa using ⟨hX.1, hX.2.trans (by norm_num)⟩) (by simpa using ⟨hY.1, hY.2.trans (by norm_num)⟩)
      (by simpa using ⟨hτ.1, hτ.2.trans (by norm_num)⟩) h1 h2

/-- Mass of the first `a` lines, read off the table of partial sums. -/
def lineSum (T : Lines.Tab) (n β : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => lineSum T n β a + dg T.CV ((β + (a + 8)) * 56 + (n + 8))

theorem lineSum_eq (B : Blk T n β N lim W e) : ∀ m ≤ n + 1, lineSum T n β m = 4194304 * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range n, tabV T n β a b
  | 0, _ => rfl
  | m + 1, h => by
    have hn := B.pack.room.2
    rw [lineSum, lineSum_eq B m (by omega), dg_eq, B.pack.cv _ (by omega) _ (by omega), ite_eq_left (by omega), Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.add_sub_cancel, mul_add]

/-- **S(k² + 3) = k** from one block. The last hypothesis is a comparison of natural numbers. -/
theorem no_cover {k : ℕ} (hk : 0 < k) (hn : n = 4 * k) (B : Blk T n β N lim W e) (R : Roots T n β W e)
    (hm : (k ^ 2 + 3) * (1000000 + e) * (2 * W) * 4194304 < 1000000 * lineSum T n β (n + 1))
    {L : ℝ} (hL : (k : ℝ) < L) : ¬ Covers (k ^ 2 + 3) (SquareCover.box L) := by
  have hm : (k ^ 2 + 3) * (1000000 + e) * (2 * W) < 1000000 * ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range n, tabV T n β a b := by
    rw [lineSum_eq B _ le_rfl] at hm; omega
  subst hn
  refine cover_bound hk (squares_of_roots B R) ?_ hL
  have hW : (0 : ℝ) < W := by exact_mod_cast B.pos
  have e1 : ((k ^ 2 + 3 : ℕ) : ENNReal) * (1 + e / 1000000) = ENNReal.ofReal (((k ^ 2 + 3 : ℕ) : ℝ) * (1 + e / 1000000)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  have e2 : (∑ a ∈ Finset.range (4 * k + 1), ∑ b ∈ Finset.range (4 * k), (tabV T (4 * k) β a b : ENNReal)) / (2 * W) =
      ENNReal.ofReal (((∑ a ∈ Finset.range (4 * k + 1), ∑ b ∈ Finset.range (4 * k), tabV T (4 * k) β a b : ℕ) : ℝ) / (2 * W)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    push_cast; norm_num
  rw [e1, e2, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), lt_div_iff₀ (by positivity)]
  have hm' : (((k ^ 2 + 3) * (1000000 + e) * (2 * W) : ℕ) : ℝ) <
      ((1000000 * ∑ a ∈ Finset.range (4 * k + 1), ∑ b ∈ Finset.range (4 * k), tabV T (4 * k) β a b : ℕ) : ℝ) := by exact_mod_cast hm
  rw [Nat.cast_mul 1000000] at hm'
  push_cast at hm' ⊢
  nlinarith

end SquareCover.Sound

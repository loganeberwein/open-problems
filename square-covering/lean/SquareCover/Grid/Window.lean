/-
  A fast kernel check that every tilted unit window over weighted lattice points has weight at most `W`.
  Core Lean only: no Mathlib import.

  For one tilt `tan (θ/2) = p/q` every point gets integer coordinates `(u, v)` along the sides, and the
  side of the square has length `N`.  The `v`-coordinates are replaced by positions `pos` such that
  `v ≤ v' < v + N` implies `pos ≤ pos' < pos + T`.  The weights of all `v`-windows of the current
  `u`-strip are the base-`2^24` digits of a single number `D`; adding or removing a point is one
  addition or subtraction, and all windows are compared with `W` by one bitwise `and`.
-/
namespace SquareCover.Grid

structure Pt where
  x : Nat
  y : Nat
  w : Nat
  deriving DecidableEq

/-- A point with a sort key and a position. -/
structure It where
  key : Nat
  pos : Nat
  pt : Pt

/-! ### Sorting by key -/

def ins (a : It) : List It → List It
  | [] => [a]
  | b :: l => match Nat.ble a.key b.key with
    | true => a :: b :: l
    | false => b :: ins a l

def fsort (l : List It) : List It := l.foldr ins []

def merge : Nat → List It → List It → List It
  | 0, l, r => l ++ r
  | _ + 1, [], r => r
  | _ + 1, a :: l, [] => a :: l
  | f + 1, a :: l, b :: r => match Nat.ble a.key b.key with
    | true => a :: merge f l (b :: r)
    | false => b :: merge f (a :: l) r

def mergePairs (n : Nat) : List (List It) → List (List It)
  | x :: y :: r => merge n x y :: mergePairs n r
  | l => l

def msort (n : Nat) : Nat → List (List It) → List It
  | _, [] => []
  | _, [x] => x
  | 0, ls => ls.flatten
  | f + 1, ls => msort n f (mergePairs n ls)

/-- Merge sort by key.  Only `Perm` is proved; sortedness is checked on the result. -/
def isort (l : List It) : List It := msort (2 * l.length + 2) 20 (l.map fun a => [a])

def sortedB : List It → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Nat.ble a.key b.key && sortedB (b :: l)

theorem merge_perm : ∀ f l r, (merge f l r).Perm (l ++ r)
  | 0, _, _ => .refl _
  | _ + 1, [], _ => .refl _
  | _ + 1, a :: l, [] => by simp [merge]
  | f + 1, a :: l, b :: r => by
      simp only [merge]
      split
      · exact (merge_perm f l (b :: r)).cons a
      · exact ((merge_perm f (a :: l) r).cons b).trans List.perm_middle.symm

theorem mergePairs_perm (n : Nat) : ∀ ls, (mergePairs n ls).flatten.Perm ls.flatten
  | [] => .refl _
  | [_] => .refl _
  | x :: y :: r => by
      simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
      exact (merge_perm _ _ _).append (mergePairs_perm n r)

theorem msort_perm (n : Nat) : ∀ f ls, (msort n f ls).Perm ls.flatten := by
  intro f
  induction f with
  | zero =>
    intro ls
    match ls with
    | [] => exact .refl _
    | [x] => simp [msort]
    | _ :: _ :: _ => exact .refl _
  | succ f ih =>
    intro ls
    match ls with
    | [] => exact .refl _
    | [x] => simp [msort]
    | x :: y :: r => exact (ih _).trans (mergePairs_perm n _)

theorem isort_perm (l : List It) : (isort l).Perm l := by
  refine (msort_perm _ _ _).trans ?_
  have : (l.map fun a => [a]).flatten = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simpa using ih
  rw [this]

theorem sortedB_sound : ∀ l, sortedB l = true → l.Pairwise fun a b => a.key ≤ b.key
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: l, h => by
      simp only [sortedB, Bool.and_eq_true] at h
      have ih := sortedB_sound (b :: l) h.2
      have hab : a.key ≤ b.key := Nat.le_of_ble_eq_true h.1
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hab
      · exact Nat.le_trans hab ((List.pairwise_cons.1 ih).1 c hc)

/-! ### Base `2^24` digits -/

/-- The powers of the base `B = 2^24`, kept folded in proofs. -/
@[irreducible] def pw (n : Nat) : Nat := 16777216 ^ n

theorem pw_def (n : Nat) : pw n = 16777216 ^ n := by unfold pw; rfl
theorem pw_zero : pw 0 = 1 := by rw [pw_def, Nat.pow_zero]
theorem pw_add (a b : Nat) : pw (a + b) = pw a * pw b := by
  rw [pw_def, pw_def, pw_def, Nat.pow_add]
theorem pw_one : pw 1 = 16777216 := by rw [pw_def, Nat.pow_one]
theorem pw_pos (n : Nat) : 0 < pw n := by rw [pw_def]; exact Nat.pow_pos (by decide)
theorem pw_two (n : Nat) : 2 ^ (24 * n) = pw n := by
  rw [Nat.pow_mul, pw_def, show (2 : Nat) ^ 24 = 16777216 from rfl]

/-- `1 + B + … + B^(n-1)`. -/
def rep (n : Nat) : Nat := (16777216 ^ n - 1) / 16777215

theorem rep_step (n r : Nat) (h : r * 16777215 + 1 = pw n) : rep n = r := by
  unfold rep
  rw [← pw_def, ← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

theorem rep_arith (c r p : Nat) (h : r * c + 1 = p) : (r * (c + 1) + 1) * c + 1 = p * (c + 1) := by
  subst h
  rw [Nat.add_mul (r * (c + 1)), Nat.add_mul (r * c), Nat.one_mul, Nat.one_mul,
    Nat.mul_right_comm r (c + 1) c, Nat.add_assoc]

theorem rep_ex : ∀ n, ∃ r, r * 16777215 + 1 = pw n
  | 0 => ⟨0, by rw [pw_zero]⟩
  | n + 1 => by
      obtain ⟨r, h⟩ := rep_ex n
      refine ⟨r * (16777215 + 1) + 1, ?_⟩
      rw [pw_add, pw_one]
      exact rep_arith 16777215 r (pw n) h

theorem rep_eq (n : Nat) : rep n * 16777215 + 1 = pw n := by
  obtain ⟨r, h⟩ := rep_ex n
  rw [rep_step n r h]; exact h

theorem rep_one : rep 1 = 1 := rep_step 1 1 (by rw [pw_one])

theorem rep_add (a b : Nat) : rep (a + b) = rep a * pw b + rep b := by
  refine rep_step _ _ ?_
  have h2 := rep_eq a
  have h3 := rep_eq b
  have e : rep a * pw b * 16777215 = rep a * 16777215 * pw b := Nat.mul_right_comm _ _ _
  rw [pw_add, ← h2, Nat.add_mul, Nat.add_mul, Nat.one_mul, e]
  omega

/-- `X` has digit `s` at place `y`, and what lies below is at most `b` times `11…1`. -/
def Dig (y s b X : Nat) : Prop :=
  ∃ hi lo, X = hi * pw (y + 1) + s * pw y + lo ∧ lo ≤ b * rep y

theorem Dig.zero (y : Nat) : Dig y 0 0 0 :=
  ⟨0, 0, by rw [Nat.zero_mul, Nat.zero_mul], Nat.zero_le _⟩

theorem Dig.add {y s b X s' b' X' : Nat} (h : Dig y s b X) (h' : Dig y s' b' X') :
    Dig y (s + s') (b + b') (X + X') := by
  obtain ⟨hi, lo, e, l⟩ := h
  obtain ⟨hi', lo', e', l'⟩ := h'
  refine ⟨hi + hi', lo + lo', ?_, ?_⟩
  · rw [Nat.add_mul, Nat.add_mul]; omega
  · rw [Nat.add_mul]; omega

theorem below_arith (a b c d x : Nat) (h : x = b * c) : a * x = a * b * c + 0 * d + 0 := by
  subst h
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc]

theorem Dig.below (w T p y : Nat) (h : y ≤ p) : Dig y 0 w (w * rep T * pw (p + 1)) :=
  ⟨w * rep T * pw (p - y), 0, below_arith _ _ _ _ _ (by
    rw [← pw_add]; exact congrArg pw (by omega)), Nat.zero_le _⟩

theorem Dig.inside (w i j p : Nat) :
    Dig (p + 1 + j) w w (w * rep (i + 1 + j) * pw (p + 1)) := by
  refine ⟨w * rep i, w * (rep j * pw (p + 1)), ?_, ?_⟩
  · rw [rep_add, rep_add, rep_one, pw_one, show p + 1 + j + 1 = 1 + j + (p + 1) by omega,
      show p + 1 + j = j + (p + 1) by omega, pw_add (1 + j), pw_add 1, pw_add j, pw_one]
    generalize rep i = a
    generalize rep j = b
    generalize pw j = c
    generalize pw (p + 1) = d
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  · refine Nat.mul_le_mul_left _ ?_
    rw [show p + 1 + j = j + (p + 1) by omega, rep_add]
    exact Nat.le_add_right _ _

theorem Dig.above (w T p j : Nat) : Dig (j + (T + (p + 1))) 0 w (w * rep T * pw (p + 1)) := by
  refine ⟨0, w * rep T * pw (p + 1), ?_, ?_⟩
  · generalize w * rep T * pw (p + 1) = a
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
  · rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    rw [rep_add, rep_add]
    omega

theorem Dig.rep_mul (w T p y : Nat) :
    Dig y (if p < y ∧ y ≤ p + T then w else 0) w (w * rep T * pw (p + 1)) := by
  by_cases h1 : y ≤ p
  · rw [ite_eq_right (by omega)]; exact Dig.below w T p y h1
  by_cases h2 : y ≤ p + T
  · rw [ite_eq_left ⟨by omega, h2⟩]
    obtain ⟨j, rfl⟩ : ∃ j, y = p + 1 + j := ⟨y - (p + 1), by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i, T = i + 1 + j := ⟨T - (1 + j), by omega⟩
    exact Dig.inside w i j p
  · rw [ite_eq_right (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, y = j + (T + (p + 1)) := ⟨y - (T + (p + 1)), by omega⟩
    exact Dig.above w T p j

/-- `w` in every place below `M`. -/
theorem Dig.full (w M y : Nat) (hy : y < M) : Dig y w w (w * rep M) := by
  obtain ⟨i, rfl⟩ : ∃ i, M = i + (1 + y) := ⟨M - (1 + y), by omega⟩
  refine ⟨w * rep i, w * rep y, ?_, Nat.le_refl _⟩
  rw [rep_add, rep_add, rep_one, Nat.one_mul, show 1 + y = y + 1 by omega]
  generalize rep i = a
  generalize pw (y + 1) = c
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The digit is read off by a bit test, as long as nothing carries. -/
theorem Dig.testBit {y s b X : Nat} (h : Dig y s b X) (hb : b ≤ 16777215) (hs : s < 16777216) :
    X.testBit (24 * y + 23) = decide (8388608 ≤ s) := by
  obtain ⟨hi, lo, e, l⟩ := h
  have hr := rep_eq y
  have hlo : lo < pw y := by
    have : b * rep y ≤ 16777215 * rep y := Nat.mul_le_mul_right _ hb
    omega
  have hd : X / pw y = hi * 16777216 + s := by
    have e' : X = lo + pw y * (hi * 16777216 + s) := by
      rw [e, pw_add, pw_one]
      generalize pw y = c
      rw [Nat.mul_add, Nat.mul_comm c s, ← Nat.mul_assoc, Nat.mul_right_comm,
        Nat.mul_comm c (hi * 16777216)]
      omega
    rw [e', Nat.add_mul_div_left _ _ (pw_pos y), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hp : (2 : Nat) ^ (24 * y + 23) = pw y * 8388608 := by
    rw [Nat.pow_add, pw_two, show (2 : Nat) ^ 23 = 8388608 from rfl]
  rw [Nat.testBit_eq_decide_div_mod_eq, hp, ← Nat.div_div_eq_div_mul, hd]
  by_cases h : 8388608 ≤ s
  · rw [decide_eq_true h, decide_eq_true_eq]; omega
  · rw [decide_eq_false h, decide_eq_false_iff_not]; omega

/-! ### The sweep -/

/-- Contribution of a point: its weight at the places `pos+1, …, pos+T`. -/
def term (R : Nat) (a : It) : Nat := (a.pt.w * R) <<< (24 * (a.pos + 1))

theorem term_eq (T : Nat) (a : It) : term (rep T) a = a.pt.w * rep T * pw (a.pos + 1) := by
  rw [term, Nat.shiftLeft_eq, pw_two]

def enc (R : Nat) : List It → Nat
  | [] => 0
  | a :: l => term R a + enc R l

def wt (l : List It) : Nat := (l.map fun e => e.pt.w).sum

/-- Weight of the points whose window places include `y`. -/
def at' (T y : Nat) (l : List It) : Nat :=
  wt (l.filter fun e => decide (e.pos < y ∧ y ≤ e.pos + T))

theorem enc_dig (T y : Nat) : ∀ l, Dig y (at' T y l) (wt l) (enc (rep T) l)
  | [] => Dig.zero y
  | a :: l => by
      have h := (Dig.rep_mul a.pt.w T a.pos y).add (enc_dig T y l)
      rw [enc, term_eq]
      have e : at' T y (a :: l) = (if a.pos < y ∧ y ≤ a.pos + T then a.pt.w else 0) + at' T y l := by
        unfold at'
        by_cases hc : a.pos < y ∧ y ≤ a.pos + T
        · rw [List.filter_cons_of_pos (by simpa using hc), ite_eq_left hc]; simp [wt]
        · rw [List.filter_cons_of_neg (by simpa using hc), ite_eq_right hc]; simp
      have e2 : wt (a :: l) = a.pt.w + wt l := by simp [wt]
      rw [e, e2]; exact h

theorem wt_filter_le (f : It → Bool) : ∀ l, wt (l.filter f) ≤ wt l
  | [] => Nat.le_refl _
  | a :: l => by
      have := wt_filter_le f l
      by_cases h : f a = true
      · rw [List.filter_cons_of_pos h]; simp only [wt, List.map_cons, List.sum_cons] at *; omega
      · rw [List.filter_cons_of_neg h]; simp only [wt, List.map_cons, List.sum_cons] at *; omega

theorem wt_filter_mono (f g : It → Bool) :
    ∀ l : List It, (∀ e ∈ l, f e = true → g e = true) → wt (l.filter f) ≤ wt (l.filter g)
  | [], _ => Nat.le_refl _
  | a :: l, h => by
      have ih := wt_filter_mono f g l fun e he => h e (List.mem_cons_of_mem _ he)
      by_cases hf : f a = true
      · rw [List.filter_cons_of_pos hf, List.filter_cons_of_pos (h a List.mem_cons_self hf)]
        simp only [wt, List.map_cons, List.sum_cons] at *; omega
      · rw [List.filter_cons_of_neg hf]
        by_cases hg : g a = true
        · rw [List.filter_cons_of_pos hg]; simp only [wt, List.map_cons, List.sum_cons] at *; omega
        · rw [List.filter_cons_of_neg hg]; exact ih

/-- One comparison of all places below `M` with `W`. -/
theorem check_sound (T M W : Nat) (l : List It) (hW : W < 8388608) (hl : wt l < 8388608)
    (h : (enc (rep T) l + (8388607 - W) * rep M) &&& (8388608 * rep M) = 0) (y : Nat) (hy : y < M) :
    at' T y l ≤ W := by
  have d1 := (enc_dig T y l).add (Dig.full (8388607 - W) M y hy)
  have ha : at' T y l ≤ wt l := wt_filter_le _ _
  have t1 := d1.testBit (by omega) (by omega)
  have t2 := (Dig.full 8388608 M y hy).testBit (by omega) (by omega)
  have t3 := congrArg (fun z => Nat.testBit z (24 * y + 23)) h
  simp only [Nat.testBit_and, Nat.zero_testBit, t1, t2] at t3
  simp at t3
  omega

/-- Add the points with key below `lim`. -/
def adv (R lim : Nat) : List It → Nat → List It × Nat
  | [], D => ([], D)
  | a :: l, D => match Nat.blt a.key lim with
    | true => adv R lim l (D + term R a)
    | false => (a :: l, D)

/-- The first argument is the number of anchors to treat.  First list: possible lowest-`u` points; `r`: points not yet in the strip; `D`: the strip. -/
def sweep (R N C H : Nat) : Nat → List It → List It → Nat → Bool
  | 0, _, _, _ => true
  | _ + 1, [], _, _ => true
  | n + 1, a :: l, r, D => match adv R (a.key + N) r D with
    | (r', D') => Nat.beq ((D' + C) &&& H) 0 && sweep R N C H n l r' (D' - term R a)

theorem enc_append (R : Nat) : ∀ l r, enc R (l ++ r) = enc R l + enc R r
  | [], r => by simp [enc]
  | a :: l, r => by simp only [List.cons_append, enc, enc_append R l r]; omega

theorem adv_spec (R lim : Nat) : ∀ r D, ∃ s, r = s ++ (adv R lim r D).1 ∧
    (adv R lim r D).2 = D + enc R s ∧ (∀ e ∈ s, e.key < lim) ∧
    ∀ b l, (adv R lim r D).1 = b :: l → lim ≤ b.key
  | [], D => ⟨[], by simp [adv, enc]⟩
  | a :: l, D => by
      by_cases h : a.key < lim
      · have hb : Nat.blt a.key lim = true := by simpa using h
        obtain ⟨s, h1, h2, h3, h4⟩ := adv_spec R lim l (D + term R a)
        refine ⟨a :: s, ?_, ?_, ?_, ?_⟩
        · simp only [adv, hb, List.cons_append]; exact congrArg _ h1
        · simp only [adv, hb, enc, h2]; omega
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact h
          · exact h3 e he
        · simpa only [adv, hb] using h4
      · have hb : Nat.blt a.key lim = false := by
          cases hc : Nat.blt a.key lim with
          | false => rfl
          | true => exact absurd (by simpa using hc) h
        refine ⟨[], by simp [adv, hb], by simp [adv, hb, enc], by simp, ?_⟩
        intro b l' e
        simp only [adv, hb, List.cons.injEq] at e
        rw [← e.1]; omega

theorem wt_append (l r : List It) : wt (l ++ r) = wt l + wt r := by simp [wt]

theorem sweep_sound (T N M W : Nat) (hN : 0 < N) (hW : W < 8388608) :
    ∀ (n : Nat) (l r : List It) (D : Nat) (s : List It), l = s ++ r → D = enc (rep T) s →
      wt l < 8388608 → (l.Pairwise fun a b => a.key ≤ b.key) →
      sweep (rep T) N ((8388607 - W) * rep M) (8388608 * rep M) n l r D = true →
      ∀ pre a t, l = pre ++ a :: t → pre.length < n → ∀ y < M,
        at' T y ((a :: t).filter fun e => decide (e.key < a.key + N)) ≤ W := by
  intro n
  induction n with
  | zero => intro l r D s _ _ _ _ _ pre a t _ h; omega
  | succ n ih =>
    intro l
    cases l with
    | nil => intro r D s _ _ _ _ _ pre a t h; simp at h
    | cons b l =>
    intro r D s hs hD hwt hsort hsw pre a t hpre hlen y hy
    obtain ⟨s1, h1, h2, h3, h4⟩ := adv_spec (rep T) (b.key + N) r D
    simp only [sweep, Bool.and_eq_true] at hsw
    obtain ⟨hchk, hrec⟩ := hsw
    -- the strip at `b`
    have hsplit : b :: l = (s ++ s1) ++ (adv (rep T) (b.key + N) r D).1 := by
      rw [List.append_assoc, ← h1]; exact hs
    have hD' : (adv (rep T) (b.key + N) r D).2 = enc (rep T) (s ++ s1) := by
      rw [h2, hD, enc_append]
    generalize (adv (rep T) (b.key + N) r D).1 = r' at *
    generalize (adv (rep T) (b.key + N) r D).2 = D' at *
    generalize s ++ s1 = st at *
    have hwst : wt st < 8388608 := by rw [hsplit, wt_append] at hwt; omega
    cases st with
    | nil =>
      have := h4 b l (by simpa using hsplit.symm)
      omega
    | cons c st =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, hsplit⟩ := hsplit
      have hsort' := List.pairwise_cons.1 hsort
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hpre
        obtain ⟨rfl, rfl⟩ := hpre
        have hle := check_sound T M W (b :: st) hW hwst
          (by rw [← hD']; exact Nat.eq_of_beq_eq_true hchk) y hy
        refine Nat.le_trans ?_ hle
        have far : r'.filter (fun e => decide (e.key < b.key + N)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          cases hr : r' with
          | nil => rw [hr] at he; simp at he
          | cons x r'' =>
            have hx := h4 x r'' hr
            rw [hr] at he
            have hp : (x :: r'').Pairwise fun a b => a.key ≤ b.key := by
              have := hsort'.2
              rw [hsplit, hr] at this
              exact (List.pairwise_append.1 this).2.1
            have : x.key ≤ e.key := by
              rcases List.mem_cons.1 he with rfl | he
              · exact Nat.le_refl _
              · exact (List.pairwise_cons.1 hp).1 e he
            simp; omega
        rw [hsplit, ← List.cons_append, List.filter_append, far, List.append_nil]
        unfold at'
        rw [List.filter_filter]
        exact wt_filter_mono _ _ _ fun e _ he => by
          simp only [Bool.and_eq_true] at he; exact he.1
      | cons d pre =>
        simp only [List.cons_append, List.cons.injEq] at hpre
        obtain ⟨rfl, hpre⟩ := hpre
        refine ih l r' _ st hsplit ?_ ?_ hsort'.2 hrec pre a t hpre
          (by simp only [List.length_cons] at hlen; omega) y hy
        · rw [hD', enc]; omega
        · simp only [wt, List.map_cons, List.sum_cons] at hwt ⊢; omega

/-! ### Positions -/

/-- Input: keys are residues `v % N`, `pos` holds `v / N`.  Output: `pos = (v / N) * T + rank`. -/
def rank (T : Nat) : Nat → Nat → List It → List It
  | _, _, [] => []
  | prev, ρ, a :: l => match Nat.beq a.key prev with
    | true => ⟨a.key, a.pos * T + ρ, a.pt⟩ :: rank T prev ρ l
    | false => ⟨a.key, a.pos * T + (ρ + 1), a.pt⟩ :: rank T a.key (ρ + 1) l

/-- The rank of each item, as a list parallel to `rank`. -/
theorem rank_spec (T : Nat) : ∀ (l : List It) (prev ρ : Nat),
    (l.Pairwise fun a b => a.key ≤ b.key) → (∀ a ∈ l, prev ≤ a.key) →
    ∃ rk : Nat → Nat, rk prev = ρ ∧ (∀ x y, prev ≤ x → x < y → (∃ a ∈ l, a.key = y) → rk x < rk y) ∧
      (∀ a ∈ l, rk a.key ≤ ρ + l.length) ∧
      rank T prev ρ l = l.map fun a => ⟨a.key, a.pos * T + rk a.key, a.pt⟩
  | [], prev, ρ, _, _ => ⟨fun _ => ρ, rfl, by simp, by simp, rfl⟩
  | a :: l, prev, ρ, hs, hp => by
      have hs' := List.pairwise_cons.1 hs
      by_cases h : a.key = prev
      · obtain ⟨rk, r1, r2, r3, r4⟩ := rank_spec T l prev ρ hs'.2
          fun b hb => hp b (List.mem_cons_of_mem _ hb)
        refine ⟨rk, r1, ?_, ?_, ?_⟩
        · rintro x y hx hxy ⟨b, hb, rfl⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · omega
          · exact r2 x _ hx hxy ⟨b, hb, rfl⟩
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · rw [h, r1]; omega
          · have := r3 b hb; simp only [List.length_cons]; omega
        · have hb : Nat.beq a.key prev = true := by simpa using h
          simp only [rank, hb, r4, List.map_cons]
          rw [h, r1]
      · have hlt : prev < a.key := by have := hp a List.mem_cons_self; omega
        obtain ⟨rk, r1, r2, r3, r4⟩ := rank_spec T l a.key (ρ + 1) hs'.2 hs'.1
        refine ⟨fun x => if x < a.key then ρ else rk x, by simp [hlt], ?_, ?_, ?_⟩
        · rintro x y hx hxy ⟨b, hb, rfl⟩
          have hab : a.key ≤ b.key := by
            rcases List.mem_cons.1 hb with rfl | hb
            · exact Nat.le_refl _
            · exact hs'.1 b hb
          have hbig : ρ + 1 ≤ rk b.key := by
            rcases Nat.lt_or_ge a.key b.key with hl | hl
            · rcases List.mem_cons.1 hb with rfl | hb
              · omega
              · have := r2 a.key b.key (Nat.le_refl _) hl ⟨b, hb, rfl⟩; omega
            · rw [show b.key = a.key by omega, r1]; omega
          simp only [show ¬ b.key < a.key by omega, ite_false]
          by_cases hxa : x < a.key
          · simp only [hxa, ite_true]; omega
          · simp only [hxa, ite_false]
            rcases List.mem_cons.1 hb with rfl | hb
            · omega
            · exact r2 x _ (by omega) hxy ⟨b, hb, rfl⟩
        · intro b hb
          have hab : a.key ≤ b.key := by
            rcases List.mem_cons.1 hb with rfl | hb
            · exact Nat.le_refl _
            · exact hs'.1 b hb
          simp only [show ¬ b.key < a.key by omega, ite_false, List.length_cons]
          rcases List.mem_cons.1 hb with rfl | hb
          · rw [r1]; omega
          · have := r3 b hb; omega
        · have hb : Nat.beq a.key prev = false := by
            cases hc : Nat.beq a.key prev with
            | false => rfl
            | true => exact absurd (by simpa using hc) h
          simp only [rank, hb, r4, List.map_cons, Nat.lt_irrefl, ite_false, r1]
          congr 1
          refine List.map_congr_left fun b hb => ?_
          have := hs'.1 b hb
          simp only [show ¬ b.key < a.key by omega, ite_false]

/-! ### The check at one tilt -/

/-- Coordinates of a point along the sides of the square, for `tan (θ/2) = p/q`, scaled by
`q² + p²`; `v` is shifted by `M · 2pq` to stay in `ℕ`. -/
def uu (p q : Nat) (a : Pt) : Nat := a.x * (q * q - p * p) + a.y * (2 * p * q)
def vv (M p q : Nat) (a : Pt) : Nat :=
  a.y * (q * q - p * p) + M * (2 * p * q) - a.x * (2 * p * q)

def resItems (M N p q : Nat) (pts : List Pt) : List It :=
  isort (pts.map fun a => ⟨vv M p q a % N, vv M p q a / N, a⟩)

def posItems (T p q : Nat) (l : List It) : List It :=
  isort ((rank T 0 0 l).map fun e => ⟨uu p q e.pt, e.pos, e.pt⟩)

/-- The points in order of `u`, with their positions. -/
def order (m M : Nat) (pts : List Pt) (p q : Nat) : List It :=
  posItems (pts.length + 1) p q (resItems M (m * (q * q + p * p)) p q pts)

def checkPre (m M W Mf : Nat) (pts : List Pt) (p q : Nat) : Bool :=
  Nat.blt W 8388608 && Nat.blt 0 (m * (q * q + p * p)) &&
  sortedB (resItems M (m * (q * q + p * p)) p q pts) &&
  sortedB (order m M pts p q) &&
  (order m M pts p q).all (fun e => Nat.blt (e.pos + (pts.length + 1)) Mf) &&
  Nat.blt (wt (order m M pts p q)) 8388608

def sweepFrom (T N W Mf n : Nat) (L : List It) : Bool :=
  sweep (rep T) N ((8388607 - W) * rep Mf) (8388608 * rep Mf) n L L 0

/-- The windows whose lowest-`u` point has rank `j n ≤ rank < (j + 1) n`. -/
def checkChunk (m M W Mf : Nat) (pts : List Pt) (n j p q : Nat) : Bool :=
  sweepFrom (pts.length + 1) (m * (q * q + p * p)) W Mf n ((order m M pts p q).drop (j * n))

/-- The two properties of the positions. -/
theorem pos_props (N T : Nat) (hN : 0 < N) (rk : Nat → Nat) (v v' : Nat)
    (hmono : v % N < v' % N → rk (v % N) < rk (v' % N))
    (hmono' : v' % N < v % N → rk (v' % N) < rk (v % N))
    (hT : rk (v % N) < T) (hT' : rk (v' % N) < T) (h1 : v ≤ v') (h2 : v' < v + N) :
    v / N * T + rk (v % N) ≤ v' / N * T + rk (v' % N) ∧
      v' / N * T + rk (v' % N) < v / N * T + rk (v % N) + T := by
  have e := Nat.div_add_mod v N
  have e' := Nat.div_add_mod v' N
  have l := Nat.mod_lt v hN
  have l' := Nat.mod_lt v' hN
  have hle : v / N ≤ v' / N := Nat.div_le_div_right h1
  have hle' : v' / N ≤ v / N + 1 := by
    have : v' / N ≤ (v + N) / N := Nat.div_le_div_right (by omega)
    rwa [Nat.add_div_right _ hN] at this
  generalize v % N = r at *
  generalize v' % N = r' at *
  rcases Nat.lt_or_ge (v / N) (v' / N) with hf | hf
  · have hf' : v' / N = v / N + 1 := by omega
    rw [hf'] at e' ⊢
    rw [Nat.mul_add, Nat.mul_one] at e'
    have hr : r' < r := by omega
    have := hmono' hr
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hf' : v' / N = v / N := by omega
    rw [hf'] at e' ⊢
    have hr : r ≤ r' := by omega
    rcases Nat.lt_or_ge r r' with hl | hl
    · have := hmono hl; omega
    · have : r = r' := by omega
      subst this; omega

theorem split_first (P : It → Bool) : ∀ l : List It, (∃ e ∈ l, P e = true) →
    ∃ pre a t, l = pre ++ a :: t ∧ P a = true ∧ ∀ e ∈ pre, P e = false
  | [], h => by obtain ⟨e, he, _⟩ := h; simp at he
  | b :: l, h => by
      by_cases hb : P b = true
      · exact ⟨[], b, l, rfl, hb, by simp⟩
      · have hb' : P b = false := by simpa using hb
        obtain ⟨pre, a, t, h1, h2, h3⟩ := split_first P l (by
          obtain ⟨e, he, hp⟩ := h
          rcases List.mem_cons.1 he with rfl | he
          · exact absurd hp hb
          · exact ⟨e, he, hp⟩)
        refine ⟨b :: pre, a, t, by rw [h1]; rfl, h2, ?_⟩
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hb'
        · exact h3 e he

theorem exists_min (f : Pt → Nat) : ∀ l : List Pt, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
      obtain ⟨c, hc, h⟩ := exists_min f (b :: l) (by simp)
      by_cases hac : f a ≤ f c
      · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans hac (h x hx)
      · refine ⟨c, List.mem_cons_of_mem _ hc, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact h x hx

/-- If the chunks `j < J` cover all points and all pass, every open square of side `m` and tilt
`2 arctan (p/q)` carries weight at most `W`. -/
theorem check_window (m M W Mf n J : Nat) (pts : List Pt) (hn : pts.Nodup) (p q : Nat)
    (h : checkPre m M W Mf pts p q = true) (hJ : pts.length ≤ J * n)
    (hch : ∀ j < J, checkChunk m M W Mf pts n j p q = true) (F : List Pt) (hF : F.Nodup) (hsub : F ⊆ pts)
    (hu : ∀ a ∈ F, ∀ b ∈ F, uu p q a < uu p q b + m * (q * q + p * p))
    (hv : ∀ a ∈ F, ∀ b ∈ F, vv M p q a < vv M p q b + m * (q * q + p * p)) :
    (F.map Pt.w).sum ≤ W := by
  by_cases hne : F = []
  · subst hne; simp
  unfold checkPre at h
  unfold checkChunk sweepFrom at hch
  unfold order at h hch
  generalize m * (q * q + p * p) = N at *
  generalize hT : pts.length + 1 = T at *
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hW, hN⟩, hs1⟩, hs2⟩, hall⟩, hwt⟩ := h
  have hW : W < 8388608 := by simpa using hW
  have hN : 0 < N := by simpa using hN
  have hwt : wt (posItems T p q (resItems M N p q pts)) < 8388608 := by simpa using hwt
  have hs2 := sortedB_sound _ hs2
  have hs1 := sortedB_sound _ hs1
  have permA : (resItems M N p q pts).Perm (pts.map fun a => ⟨vv M p q a % N, vv M p q a / N, a⟩) :=
    isort_perm _
  obtain ⟨rk, _, r2, r3, r4⟩ := rank_spec T (resItems M N p q pts) 0 0 hs1 (fun _ _ => Nat.zero_le _)
  -- the final list, up to order
  let g : Pt → It := fun a => ⟨uu p q a, vv M p q a / N * T + rk (vv M p q a % N), a⟩
  have permL : (posItems T p q (resItems M N p q pts)).Perm (pts.map g) := by
    unfold posItems
    refine (isort_perm _).trans ?_
    rw [r4, List.map_map]
    refine (permA.map _).trans ?_
    rw [List.map_map]
    exact .refl _
  have hrk : ∀ a ∈ pts, rk (vv M p q a % N) < T := by
    intro a ha
    have := r3 ⟨vv M p q a % N, vv M p q a / N, a⟩ (permA.mem_iff.2 (List.mem_map.2 ⟨a, ha, rfl⟩))
    have hl := permA.length_eq
    simp only [List.length_map] at hl
    simp only at this
    omega
  have hmono : ∀ a, ∀ b ∈ pts, vv M p q a % N < vv M p q b % N →
      rk (vv M p q a % N) < rk (vv M p q b % N) := fun a b hb hab =>
    r2 _ _ (Nat.zero_le _) hab
      ⟨⟨vv M p q b % N, vv M p q b / N, b⟩, permA.mem_iff.2 (List.mem_map.2 ⟨b, hb, rfl⟩), rfl⟩
  generalize posItems T p q (resItems M N p q pts) = L at *
  have hLg : ∀ e ∈ L, e = g e.pt ∧ e.pt ∈ pts := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (permL.mem_iff.1 he)
    exact ⟨rfl, ha⟩
  -- the weight of `F` as a filtered weight of `L`
  let P : It → Bool := fun e => decide (e.pt ∈ F)
  have hsum : (F.map Pt.w).sum = wt (L.filter P) := by
    have e1 : (L.filter P).Perm ((pts.filter fun a => decide (a ∈ F)).map g) := by
      refine (permL.filter P).trans ?_
      rw [List.filter_map]
      exact .refl _
    have e2 : (pts.filter fun a => decide (a ∈ F)).Perm F := by
      refine (List.perm_ext_iff_of_nodup (hn.filter _) hF).2 fun a => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    unfold wt
    rw [((e1.trans (e2.map g)).map fun e => e.pt.w).sum_nat, List.map_map]
    rfl
  -- lowest points in both directions
  obtain ⟨b0, hb0, hbmin⟩ := exists_min (vv M p q) F hne
  obtain ⟨pre, a, t, hL, haP, hpre⟩ := split_first P L ⟨g b0,
    permL.mem_iff.2 (List.mem_map.2 ⟨b0, hsub hb0, rfl⟩), by simpa [P, g] using hb0⟩
  have haF : a.pt ∈ F := by simpa [P] using haP
  have haL : a ∈ L := by rw [hL]; simp
  have hb0L : g b0 ∈ L := permL.mem_iff.2 (List.mem_map.2 ⟨b0, hsub hb0, rfl⟩)
  have hy : (g b0).pos + T < Mf := by
    have := List.all_eq_true.1 hall _ hb0L
    simpa using this
  -- the chunk of `a`
  have hLlen : L.length = pts.length := by rw [permL.length_eq, List.length_map]
  have hprelen : pre.length < pts.length := by
    rw [← hLlen, hL, List.length_append, List.length_cons]; omega
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hJ; omega
    · exact h0
  have hdm := Nat.div_add_mod pre.length n
  have hml := Nat.mod_lt pre.length hn0
  have hjJ : pre.length / n < J := (Nat.div_lt_iff_lt_mul hn0).2 (by omega)
  have hsw := hch _ hjJ
  generalize hj : pre.length / n = j at *
  have hjn : j * n ≤ pre.length := by rw [Nat.mul_comm]; omega
  have hdrop : L.drop (j * n) = pre.drop (j * n) ++ a :: t := by
    rw [hL, List.drop_append_of_le_length hjn]
  have hsplitL : L = L.take (j * n) ++ L.drop (j * n) := (List.take_append_drop _ _).symm
  have hwt' : wt (L.drop (j * n)) < 8388608 := by
    rw [hsplitL, wt_append] at hwt; omega
  have key := sweep_sound T N Mf W hN hW n _ _ 0 [] rfl rfl hwt'
    (hs2.sublist (List.drop_sublist _ _)) hsw (pre.drop (j * n)) a t hdrop
    (by rw [List.length_drop, Nat.mul_comm]; omega) ((g b0).pos + T) hy
  refine Nat.le_trans ?_ key
  rw [hsum, hL, List.filter_append]
  have hpre0 : pre.filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; simp [hpre e he]
  rw [hpre0, List.nil_append]
  unfold at'
  rw [List.filter_filter]
  refine wt_filter_mono _ _ _ fun e he hPe => ?_
  have heF : e.pt ∈ F := by simpa [P] using hPe
  have heL : e ∈ L := by rw [hL]; exact List.mem_append_right _ he
  obtain ⟨ee, epts⟩ := hLg e heL
  obtain ⟨ea, _⟩ := hLg a haL
  have hk : e.key < a.key + N := by
    rw [ee, ea]; exact hu _ heF _ haF
  have hpp := pos_props N T hN rk (vv M p q b0) (vv M p q e.pt)
    (hmono b0 e.pt epts) (hmono e.pt b0 (hsub hb0)) (hrk _ (hsub hb0)) (hrk _ epts)
    (hbmin _ heF) (hv _ heF _ hb0)
  have ep : e.pos = vv M p q e.pt / N * T + rk (vv M p q e.pt % N) := by
    have := congrArg It.pos ee; exact this
  have bp : (g b0).pos = vv M p q b0 / N * T + rk (vv M p q b0 % N) := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- What the geometry needs at one sample angle. -/
def Win (m M W : Nat) (pts : List Pt) (p q : Nat) : Prop :=
  ∀ F : List Pt, F.Nodup → F ⊆ pts →
    (∀ a ∈ F, ∀ b ∈ F, uu p q a < uu p q b + m * (q * q + p * p)) →
    (∀ a ∈ F, ∀ b ∈ F, vv M p q a < vv M p q b + m * (q * q + p * p)) →
    (F.map Pt.w).sum ≤ W

/-! ### Distinctness and symmetry of the point list, in `O(n log n)` steps -/

def swap (a : Pt) : Pt := ⟨a.y, a.x, a.w⟩

def lexLt (a b : Pt) : Bool := Nat.blt a.x b.x || (Nat.beq a.x b.x && Nat.blt a.y b.y)

def lexB : List Pt → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => lexLt a b && lexB (b :: l)

theorem lexLt_iff (a b : Pt) : lexLt a b = true ↔ a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y) := by
  simp [lexLt]

theorem lexB_sound : ∀ l, lexB l = true → l.Pairwise fun a b => lexLt a b = true
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: l, h => by
      simp only [lexB, Bool.and_eq_true] at h
      have ih := lexB_sound (b :: l) h.2
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.1
      · have h1 := (lexLt_iff _ _).1 h.1
        have h2 := (lexLt_iff _ _).1 ((List.pairwise_cons.1 ih).1 c hc)
        exact (lexLt_iff _ _).2 (by omega)

theorem nodup_of_lex (l : List Pt) (h : lexB l = true) : l.Nodup := by
  refine (lexB_sound l h).imp fun {a b} hab e => ?_
  subst e
  have := (lexLt_iff _ _).1 hab
  omega

def eqB : List Pt → List Pt → Bool
  | [], [] => true
  | a :: l, b :: r => Nat.beq a.x b.x && Nat.beq a.y b.y && Nat.beq a.w b.w && eqB l r
  | _, _ => false

theorem eqB_sound : ∀ l r, eqB l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqB] at h
  | _ :: _, [], h => by simp [eqB] at h
  | ⟨_, _, _⟩ :: l, ⟨_, _, _⟩ :: r, h => by
      simp only [eqB, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      rw [eqB_sound l r h4]
      simp only [Nat.beq_eq] at h1 h2 h3
      rw [h1, h2, h3]

/-- The reflected list, sorted again, is the list. -/
def symmB (l : List Pt) : Bool :=
  eqB ((isort (l.map fun a => ⟨a.y * 1048576 + a.x, 0, swap a⟩)).map It.pt) l

theorem symm_of_symmB (l : List Pt) (h : symmB l = true) : ∀ a ∈ l, swap a ∈ l := by
  intro a ha
  have e := eqB_sound _ _ h
  have hm : swap a ∈ (isort (l.map fun a => ⟨a.y * 1048576 + a.x, 0, swap a⟩)).map It.pt :=
    List.mem_map.2 ⟨⟨a.y * 1048576 + a.x, 0, swap a⟩,
      (isort_perm _).mem_iff.2 (List.mem_map.2 ⟨a, ha, rfl⟩), rfl⟩
  rw [e] at hm
  exact hm

end SquareCover.Grid

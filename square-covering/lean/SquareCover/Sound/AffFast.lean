import SquareCover.Sound.AffTables

/-! The same table test, arranged for the kernel: the packed numbers are halved on the way down, so no long number is kept
for every digit. -/

namespace SquareCover.Sound

/-- `k (l.map g)` with every entry evaluated. -/
def fmap (g : ℕ → ℕ) : List ℕ → (List ℕ → Bool) → Bool
  | [], k => k []
  | x :: xs, k => Aff.force (g x) fun y => fmap g xs fun ys => k (y :: ys)
def fmap1 (g : ℕ → ℕ) : List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], k => k []
  | x :: xs, k => Aff.force (g x.1) fun y => Aff.force (g x.2) fun z => fmap1 g xs fun ys => k ((y, z) :: ys)
def fmap2 (g : ℕ → ℕ) : List (List (ℕ × ℕ)) → (List (List (ℕ × ℕ)) → Bool) → Bool
  | [], k => k []
  | x :: xs, k => fmap1 g x fun y => fmap2 g xs fun ys => k (y :: ys)

def dbl (g : ℕ → ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (g c.1, g c.2)

theorem fmap_eq (g : ℕ → ℕ) : ∀ l k, fmap g l k = k (l.map g)
  | [], _ => rfl
  | x :: xs, k => by rw [fmap, aforce_eq, fmap_eq g xs]; rfl
theorem fmap1_eq (g : ℕ → ℕ) : ∀ l k, fmap1 g l k = k (l.map (dbl g))
  | [], _ => rfl
  | x :: xs, k => by rw [fmap1, aforce_eq, aforce_eq, fmap1_eq g xs]; rfl
theorem fmap2_eq (g : ℕ → ℕ) : ∀ l k, fmap2 g l k = k (l.map (List.map (dbl g)))
  | [], _ => rfl
  | x :: xs, k => by rw [fmap2, fmap1_eq, fmap2_eq g xs]; rfl

def walk (f : ℕ → List ℕ → List (List (ℕ × ℕ)) → Bool) : ℕ → ℕ → List ℕ → List (List (ℕ × ℕ)) → Bool
  | 0, b, xs, cs => f b xs cs
  | d + 1, b, xs, cs => Aff.force (48 * 2 ^ d) fun s => Aff.force (2 ^ s) fun m =>
    match (fmap (fun x => Nat.mod x m) xs fun xs => fmap2 (fun x => Nat.mod x m) cs fun cs => walk f d b xs cs) with
    | true => Aff.force (b + 2 ^ d) fun b => fmap (fun x => Nat.shiftRight x s) xs fun xs => fmap2 (fun x => Nat.shiftRight x s) cs fun cs => walk f d b xs cs
    | false => false

theorem dg_low {d i : ℕ} (x : ℕ) (h : i < 2 ^ d) : dg (Nat.mod x (2 ^ (48 * 2 ^ d))) i = dg x i := by
  rw [dg_eq, dg_eq, show Nat.mod x (2 ^ (48 * 2 ^ d)) = x % 2 ^ (48 * 2 ^ d) from rfl]
  unfold dig
  obtain ⟨e, he⟩ : ∃ e, 48 * 2 ^ d = 48 * i + (48 + e) := ⟨48 * 2 ^ d - 48 * i - 48, by omega⟩
  rw [he, pow_add 2 (48 * i), Nat.mod_mul_right_div_self, pow_add 2 48, Nat.mod_mul_right_mod]

theorem dg_high {d i : ℕ} (x : ℕ) : dg (Nat.shiftRight x (48 * 2 ^ d)) i = dg x (2 ^ d + i) := by
  rw [dg_eq, dg_eq, show Nat.shiftRight x (48 * 2 ^ d) = x >>> (48 * 2 ^ d) from rfl, Nat.shiftRight_eq_div_pow]
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_add, mul_add]

theorem walk_spec {f : ℕ → List ℕ → List (List (ℕ × ℕ)) → Bool} : ∀ (d b : ℕ) (xs : List ℕ) (cs : List (List (ℕ × ℕ))),
    (∀ x ∈ xs, x < 2 ^ (48 * 2 ^ d)) → (∀ r ∈ cs, ∀ c ∈ r, c.1 < 2 ^ (48 * 2 ^ d) ∧ c.2 < 2 ^ (48 * 2 ^ d)) → walk f d b xs cs = true →
    ∀ i < 2 ^ d, f (b + i) (xs.map fun x => dg x i) (cs.map (List.map (dbl fun x => dg x i))) = true
  | 0, b, xs, cs, h1, h2, h, i, hi => by
    have hi : i = 0 := by simpa using hi
    subst hi
    have e : ∀ x < 2 ^ (48 * 2 ^ 0), dg x 0 = x := fun x hx => by
      rw [dg_eq]; unfold dig; rw [Nat.mul_zero, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by simpa using hx)
    have e1 : (xs.map fun x => dg x 0) = xs := by
      conv_rhs => rw [← List.map_id xs]
      exact List.map_congr_left fun x hx => e x (h1 x hx)
    have e2 : (cs.map (List.map (dbl fun x => dg x 0))) = cs := by
      conv_rhs => rw [← List.map_id cs]
      refine List.map_congr_left fun r hr => ?_
      conv_rhs => rw [id, ← List.map_id r]
      exact List.map_congr_left fun c hc => Prod.ext (e _ (h2 r hr c hc).1) (e _ (h2 r hr c hc).2)
    rw [e1, e2, Nat.add_zero]; exact h
  | d + 1, b, xs, cs, h1, h2, h, i, hi => by
    rw [walk, aforce_eq, aforce_eq] at h
    split at h
    · rename_i g
      rw [fmap_eq, fmap2_eq] at g
      rw [aforce_eq, fmap_eq, fmap2_eq] at h
      have pw : 2 ^ (48 * 2 ^ (d + 1)) = 2 ^ (48 * 2 ^ d) * 2 ^ (48 * 2 ^ d) := by rw [← pow_add]; congr 1; ring
      have hs : ∀ x < 2 ^ (48 * 2 ^ (d + 1)), Nat.shiftRight x (48 * 2 ^ d) < 2 ^ (48 * 2 ^ d) := fun x hx => by
        rw [show Nat.shiftRight x (48 * 2 ^ d) = x >>> (48 * 2 ^ d) from rfl, Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rwa [← pw])
      have hm : ∀ x : ℕ, Nat.mod x (2 ^ (48 * 2 ^ d)) < 2 ^ (48 * 2 ^ d) := fun x => Nat.mod_lt _ (by positivity)
      rcases lt_or_ge i (2 ^ d) with c | c
      · have := walk_spec d b _ _ (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact hm y)
          (fun r hr c hc => by obtain ⟨r', _, rfl⟩ := List.mem_map.1 hr; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hc; exact ⟨hm _, hm _⟩) g i c
        rw [List.map_map, List.map_map] at this
        convert this using 2
        · exact List.map_congr_left fun x _ => (dg_low x c).symm
        · refine List.map_congr_left fun r _ => ?_
          rw [Function.comp, List.map_map]
          exact List.map_congr_left fun y _ => Prod.ext (dg_low y.1 c).symm (dg_low y.2 c).symm
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
        have := walk_spec d (b + 2 ^ d) _ _ (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hs y (h1 y hy))
          (fun r hr c hc => by
            obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
            exact ⟨hs _ (h2 r' hr' y hy).1, hs _ (h2 r' hr' y hy).2⟩) h j (by rw [pow_succ] at hi; omega)
        rw [List.map_map, List.map_map, add_assoc] at this
        convert this using 2
        · exact List.map_congr_left fun x _ => (dg_high x).symm
        · refine List.map_congr_left fun r _ => ?_
          rw [Function.comp, List.map_map]
          exact List.map_congr_left fun y _ => Prod.ext (dg_high y.1).symm (dg_high y.2).symm
    · exact Bool.noConfusion h

/-- Digits `512 m, …, 512 m + 511`. -/
def part (f : ℕ → List ℕ → List (List (ℕ × ℕ)) → Bool) (m : ℕ) (xs : List ℕ) (cs : List (List (ℕ × ℕ))) : Bool :=
  Aff.force (24576 * m) fun s => Aff.force (2 ^ 24576) fun M =>
  fmap (fun x => Nat.mod (Nat.shiftRight x s) M) xs fun xs => fmap2 (fun x => Nat.mod (Nat.shiftRight x s) M) cs fun cs => Aff.force (512 * m) fun b => walk f 9 b xs cs

theorem dg_part {m i : ℕ} (x : ℕ) (h : i < 512) : dg (Nat.mod (Nat.shiftRight x (24576 * m)) (2 ^ 24576)) i = dg x (512 * m + i) := by
  have := dg_low (d := 9) (Nat.shiftRight x (24576 * m)) (by simpa using h)
  rw [show 48 * 2 ^ 9 = 24576 by norm_num] at this
  rw [this, dg_eq, dg_eq, show Nat.shiftRight x (24576 * m) = x >>> (24576 * m) from rfl, Nat.shiftRight_eq_div_pow]
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring

theorem part_spec {f : ℕ → List ℕ → List (List (ℕ × ℕ)) → Bool} {m : ℕ} {xs : List ℕ} {cs : List (List (ℕ × ℕ))} (h : part f m xs cs = true) :
    ∀ i < 512, f (512 * m + i) (xs.map fun x => dg x (512 * m + i)) (cs.map (List.map (dbl fun x => dg x (512 * m + i)))) = true := by
  intro i hi
  rw [part, aforce_eq, aforce_eq, fmap_eq, fmap2_eq, aforce_eq] at h
  have hm : ∀ x : ℕ, Nat.mod (Nat.shiftRight x (24576 * m)) (2 ^ 24576) < 2 ^ (48 * 2 ^ 9) := fun x => by
    rw [show 48 * 2 ^ 9 = 24576 by norm_num]; exact Nat.mod_lt _ (by positivity)
  have := walk_spec 9 (512 * m) _ _ (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact hm y)
    (fun r hr c hc => by obtain ⟨r', _, rfl⟩ := List.mem_map.1 hr; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hc; exact ⟨hm _, hm _⟩) h i (by simpa using hi)
  rw [List.map_map, List.map_map] at this
  convert this using 2
  · exact List.map_congr_left fun x _ => (dg_part x hi).symm
  · refine List.map_congr_left fun r _ => ?_
    rw [Function.comp, List.map_map]
    exact List.map_congr_left fun y _ => Prod.ext (dg_part y.1 hi).symm (dg_part y.2 hi).symm

/-! ### The test at one digit -/

def rowD (f : ℕ → ℕ) (la : ℕ) (inn : Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | c :: cs, n => match Nat.ble c.1 32768 && Nat.ble c.2 32768 && cond inn (Aff.force (f n) fun v => Nat.beq c.1 (v - la) && Nat.beq c.2 (la - v)) true with
    | true => rowD f la inn cs (n + 1)
    | false => false
def allD (f : ℕ → ℕ → ℕ) (la : ℕ) (inn : Bool) : List (List (ℕ × ℕ)) → ℕ → Bool
  | [], _ => true
  | r :: rs, n => match Nat.beq r.length 7 && rowD (fun m => f m n) la inn r 0 with
    | true => allD f la inn rs (n + 1)
    | false => false

theorem rowD_eq (f : ℕ → ℕ) (la i : ℕ) (inn : Bool) : ∀ cs n, rowD f la inn (cs.map (dbl fun x => dg x i)) n = cellRow f la i inn cs n
  | [], _ => rfl
  | c :: cs, n => by rw [List.map_cons, rowD, cellRow, rowD_eq f la i inn cs]; simp only [aforce_eq]; rfl
theorem allD_eq (f : ℕ → ℕ → ℕ) (la i : ℕ) (inn : Bool) : ∀ cs n, allD f la inn (cs.map (List.map (dbl fun x => dg x i))) n = cellAll f la i inn cs n
  | [], _ => rfl
  | c :: cs, n => by rw [List.map_cons, allD, cellAll, allD_eq f la i inn cs, rowD_eq, List.length_map]; rfl

def tstD (N : NM) (W lim r a b : ℕ) : List ℕ → List (List (ℕ × ℕ)) → Bool
  | [g, l, wv, wh, cv, ch, cv', ch'], cs =>
    Nat.beq g 140737488355328 && Nat.ble 140737488355328 l && Nat.ble l 211106232532992 &&
    Nat.beq wv (N.v r (a + 1) b) && Nat.ble wv 16384 && Nat.beq wh (N.h r (b + 1) a) && Nat.ble wh 16384 &&
    Nat.beq cv (cond (Nat.ble 1 b) (cv' + 4194304 * N.v r (a + 1) (b - 1)) 0) && Nat.ble cv 1099511627776 &&
    Nat.beq ch (cond (Nat.ble 1 a) (ch' + 4194304 * N.h r (b + 1) (a - 1)) 0) && Nat.ble ch 1099511627776 &&
    Aff.force (W - (l - (140737488355328 + lim)) / 16777216) fun la =>
    cond (Nat.ble a 25 && Nat.ble b 25) (Nat.beq l (140737488355328 + (lim + (W - la) * 16777216)) && Nat.ble la W) true &&
    allD (fun m n => N.r r (a + 1 + m) (b + 1 + n)) la (Nat.ble a 25 && Nat.ble b 25) cs 0
  | _, _ => false

def tst (N : NM) (W lim i : ℕ) (xs : List ℕ) (cs : List (List (ℕ × ℕ))) : Bool := Nat.ble 5760 i ||
  (Aff.force i fun i => Aff.force (i / 1440) fun r => Aff.force (i % 1440 / 40) fun a => Aff.force (i % 40) fun b => tstD N W lim r a b xs cs)

def tabs8 (T : Aff.Tab) : List ℕ := [T.G, T.L, T.WV, T.WH, T.CV, T.CH, Nat.mod (T.CV * 2 ^ 48) (2 ^ 393216), Nat.mod (T.CH * 2 ^ 1920) (2 ^ 393216)]

theorem dg_up {e x i : ℕ} (h1 : e ≤ i) (h2 : i < 2 ^ 13) : dg (Nat.mod (x * 2 ^ (48 * e)) (2 ^ 393216)) i = dg x (i - e) := by
  have := dg_low (d := 13) (x * 2 ^ (48 * e)) h2
  rw [show 48 * 2 ^ 13 = 393216 by norm_num] at this
  rw [this, dg_eq, dg_eq]
  unfold dig
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [Nat.add_sub_cancel_left, mul_add, pow_add, mul_comm x, Nat.mul_div_mul_left _ _ (by positivity)]

theorem dig_up {x e f : ℕ} (hx : Nat.ble (x + 1) (2 ^ e) = true) (h : e ≤ f) : x < 2 ^ f :=
  lt_of_lt_of_le (Nat.le_of_ble_eq_true hx) (Nat.pow_le_pow_right (by norm_num) h)

theorem nmod_lt (x e : ℕ) {f : ℕ} (h : f = e) : Nat.mod x (2 ^ e) < 2 ^ f := by subst h; exact Nat.mod_lt x (by positivity)

theorem tab_of_walk {T : Aff.Tab} {N : NM} {W lim : ℕ} (h : ∀ m < 12, part (tst N W lim) m (tabs8 T) T.cells = true) :
    allFrom (entA T N W lim) 13 0 = true := by
  have all : ∀ (g : ℕ → Bool) (d b : ℕ), (∀ i, b ≤ i → i < b + 2 ^ d → g i = true) → allFrom g d b = true := by
    intro g d
    induction d with
    | zero => intro b hb; exact hb b le_rfl (by simp)
    | succ d ih =>
      intro b hb
      rw [pow_succ] at hb
      rw [allFrom, force_eq, ih b fun i h1 h2 => hb i h1 (by omega)]
      exact ih _ fun i h1 h2 => hb i (by omega) (by omega)
  refine all _ _ _ fun i _ hi => ?_
  have hi' : i < 2 ^ 13 := by simpa using hi
  by_cases h5 : 5760 ≤ i
  · rw [entA, Nat.ble_eq_true_of_le h5]; rfl
  have k := part_spec (h (i / 512) (by omega)) (i % 512) (by omega)
  rw [show 512 * (i / 512) + i % 512 = i by omega, tst, Bool.or_eq_true] at k
  rw [entA, Bool.or_eq_true]
  refine k.imp id fun k => ?_
  rw [aforce_eq, aforce_eq, aforce_eq, aforce_eq] at k ⊢
  have c1 : (cond (Nat.ble 1 (i % 40)) (dg (Nat.mod (T.CV * 2 ^ 48) (2 ^ 393216)) i + 4194304 * N.v (i / 1440) (i % 1440 / 40 + 1) (i % 40 - 1)) 0) =
      cond (Nat.ble 1 (i % 40)) (dg T.CV (i - 1) + 4194304 * N.v (i / 1440) (i % 1440 / 40 + 1) (i % 40 - 1)) 0 := by
    rw [cond_ble, cond_ble]
    split_ifs with c
    · rw [show (48 : ℕ) = 48 * 1 by norm_num, dg_up (e := 1) (by omega) hi']
    · rfl
  have c2 : (cond (Nat.ble 1 (i % 1440 / 40)) (dg (Nat.mod (T.CH * 2 ^ 1920) (2 ^ 393216)) i + 4194304 * N.h (i / 1440) (i % 40 + 1) (i % 1440 / 40 - 1)) 0) =
      cond (Nat.ble 1 (i % 1440 / 40)) (dg T.CH (i - 40) + 4194304 * N.h (i / 1440) (i % 40 + 1) (i % 1440 / 40 - 1)) 0 := by
    rw [cond_ble, cond_ble]
    split_ifs with c
    · rw [show (1920 : ℕ) = 48 * 40 by norm_num, dg_up (e := 40) (by omega) hi']
    · rfl
  simp only [tabs8, List.map_cons, List.map_nil, tstD] at k
  rw [c1, c2] at k
  simp only [aforce_eq, allD_eq] at k
  simp only [entA1, aforce_eq]
  exact k

end SquareCover.Sound

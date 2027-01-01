/-
SAT encoding of a counterexample to `NoTwelve` (twelve 4-sets on at most 19 points),
with soundness of every clause.  Variables are numbered by their meaning, so that the
assignment given by a model is computed from the number.
-/
import Hypergraph5.TH.Run

namespace NT

open TH

/-! ### The seventeen cases -/

/-- sizes `|A∩B|, |A∩C|, |B∩C|, |A∩B∩C|` of the first three sets -/
def types : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 3, 3, 3), (3, 3, 3, 2), (3, 3, 2, 2), (3, 2, 2, 2), (3, 2, 2, 1), (3, 2, 1, 1),
   (3, 1, 1, 1), (3, 1, 1, 0), (2, 2, 2, 2), (2, 2, 2, 1), (2, 2, 2, 0), (2, 2, 1, 1),
   (2, 2, 1, 0), (2, 1, 1, 1), (2, 1, 1, 0), (1, 1, 1, 1), (1, 1, 1, 0)]

def typ (j : ℕ) : ℕ × ℕ × ℕ × ℕ := types.getD j (0, 0, 0, 0)

/-- the point set of the `v`-th of the three sets of the region pattern with pairwise
intersections `a b c` and triple intersection `t`, as a bit mask; the regions are numbered
`ABC, AB, AC, BC, A, B, C` -/
def canonMask (a b c t v : ℕ) : ℕ :=
  let n1 := t
  let n2 := n1 + (a - t)
  let n3 := n2 + (b - t)
  let n4 := n3 + (c - t)
  let n5 := n4 + (4 + t - a - b)
  let n6 := n5 + (4 + t - a - c)
  let n7 := n6 + (4 + t - b - c)
  let I : ℕ → ℕ → ℕ := fun l h => 2 ^ h - 2 ^ l
  match v with
  | 0 => I 0 n1 + I n1 n2 + I n2 n3 + I n4 n5
  | 1 => I 0 n1 + I n1 n2 + I n3 n4 + I n5 n6
  | _ => I 0 n1 + I n2 n3 + I n3 n4 + I n6 n7

def canon (cs v p : ℕ) : Bool :=
  (canonMask (typ cs).1 (typ cs).2.1 (typ cs).2.2.1 (typ cs).2.2.2 v).testBit p

/-! ### Variables -/

/-- variable of type `ty` with parameters `m < 4096`, `i < 256`, `k` -/
def var (ty m i k : ℕ) : ℕ := ty + 16 * (m + 4096 * (i + 256 * k))

def pos (v : ℕ) : ℕ := 2 * v
def neg (v : ℕ) : ℕ := 2 * v + 1

/-- the members of the set of indices with bit mask `m` -/
def bits (m : ℕ) : List ℕ := (List.range 12).filter fun v => m.testBit v

/-- the list counted by counter family `f` with parameter `m` -/
def base (f m : ℕ) : List ℕ :=
  match f with
  | 0 => (List.range 19).map fun p => var 0 m p 0
  | 1 => (List.range 12).map fun v => var 0 v m 0
  | 2 => (List.range 19).map fun p => var 1 m p 0
  | 3 => (List.range 19).map fun p => var 2 m p 0
  | 4 => ((List.range 12).filter fun w => !m.testBit w).map fun w => var 4 m w 0
  | _ => []

/-! Comparison chains: `c < 16` compares the sets `c` and `c+1`, `c = 16 + p` compares the
points `p` and `p+1`. -/

def ln (cs c : ℕ) : ℕ :=
  if c < 16 then (if 3 ≤ c ∧ c < 11 then 19 else 0)
  else if c - 16 < 18 ∧ canon cs 0 (c - 16) = canon cs 0 (c - 16 + 1) ∧
      canon cs 1 (c - 16) = canon cs 1 (c - 16 + 1) ∧
      canon cs 2 (c - 16) = canon cs 2 (c - 16 + 1) then 12 else 0

def vu (c i : ℕ) : ℕ := if c < 16 then var 0 c i 0 else var 0 i (c - 16) 0
def vv (c i : ℕ) : ℕ := if c < 16 then var 0 (c + 1) i 0 else var 0 i (c - 16 + 1) 0

/-! ### The clauses -/

/-- the `j`-th arrangement of the three numbers -/
def perm (j a b c : ℕ) : ℕ × ℕ × ℕ :=
  match j with
  | 0 => (a, b, c)
  | 1 => (a, c, b)
  | 2 => (b, a, c)
  | 3 => (b, c, a)
  | 4 => (c, a, b)
  | _ => (c, b, a)

/-- "the intersection of the pair `m` does not have size `s`" -/
def notSize (m s : ℕ) : List ℕ :=
  neg (var 10 m 18 (s - 1)) :: (if s < 3 then [pos (var 10 m 18 s)] else [])

def need (k tot : ℕ) : ℕ := max ((84 * k + 16 - 15 * tot) / 17) 1

/-- The clause with the given kind and parameters in case `cs`; `[]` if not meaningful. -/
def genOf (cs kind m i k : ℕ) : List ℕ :=
  match kind with
  -- the intersection of the sets in `m`
  | 0 => if m < 4096 ∧ i < 19 ∧ k ∈ bits m then [neg (var 1 m i 0), pos (var 0 k i 0)] else []
  | 1 => if m < 4096 ∧ i < 19 then
      pos (var 1 m i 0) :: (bits m).map (fun v => neg (var 0 v i 0)) else []
  -- the union of the sets in `m`
  | 2 => if m < 4096 ∧ i < 19 ∧ k ∈ bits m then [neg (var 0 k i 0), pos (var 2 m i 0)] else []
  | 3 => if m < 4096 ∧ i < 19 then
      neg (var 2 m i 0) :: (bits m).map (fun v => pos (var 0 v i 0)) else []
  -- point `k` of set `i` outside the union of `m`
  | 4 => if m < 4096 ∧ i < 12 ∧ k < 19 then [neg (var 3 m i k), pos (var 0 i k 0)] else []
  | 5 => if m < 4096 ∧ i < 12 ∧ k < 19 then [neg (var 3 m i k), neg (var 2 m k 0)] else []
  | 6 => if m < 4096 ∧ i < 12 ∧ k < 19 then
      [pos (var 3 m i k), neg (var 0 i k 0), pos (var 2 m k 0)] else []
  -- set `i` is contained in the union of `m` unless it has a point outside
  | 7 => if m < 4096 ∧ i < 12 then
      pos (var 4 m i 0) :: (List.range 19).map (fun p => pos (var 3 m i p)) else []
  -- counters; here `m = f + 8 * m'`
  | 8 => if m / 8 < 4096 ∧ 1 ≤ i ∧ i < (base (m % 8) (m / 8)).length ∧ k < 20 then
      [neg (var (8 + m % 8) (m / 8) (i - 1) k), pos (var (8 + m % 8) (m / 8) i k)] else []
  | 9 => if m / 8 < 4096 ∧ i < (base (m % 8) (m / 8)).length ∧ k < 20 ∧ (k = 0 ∨ 1 ≤ i) then
      neg ((base (m % 8) (m / 8)).getD i 0) :: pos (var (8 + m % 8) (m / 8) i k) ::
        (if k = 0 then [] else [neg (var (8 + m % 8) (m / 8) (i - 1) (k - 1))]) else []
  | 10 => if m / 8 < 4096 ∧ i < (base (m % 8) (m / 8)).length ∧ k < 20 then
      neg (var (8 + m % 8) (m / 8) i k) :: pos ((base (m % 8) (m / 8)).getD i 0) ::
        (if i = 0 then [] else [pos (var (8 + m % 8) (m / 8) (i - 1) k)]) else []
  | 11 => if m / 8 < 4096 ∧ i < (base (m % 8) (m / 8)).length ∧ k < 20 ∧ 1 ≤ k then
      neg (var (8 + m % 8) (m / 8) i k) ::
        (if i = 0 then [] else [pos (var (8 + m % 8) (m / 8) (i - 1) (k - 1)),
          pos (var (8 + m % 8) (m / 8) (i - 1) k)]) else []
  -- every set has four points
  | 12 => if m < 12 then [pos (var 8 m 18 3)] else []
  | 13 => if m < 12 then [neg (var 8 m 18 4)] else []
  -- every point is in at most five sets
  | 14 => if m < 19 then [neg (var 9 m 11 5)] else []
  -- two sets meet, in at most three points
  | 15 => if m < 4096 ∧ (bits m).length = 2 then
      (List.range 19).map (fun p => pos (var 1 m p 0)) else []
  | 16 => if m < 4096 ∧ (bits m).length = 2 then [neg (var 10 m 18 3)] else []
  -- no reducible set of two to four sets
  | 17 => if m < 4096 ∧ 2 ≤ (bits m).length ∧ (bits m).length ≤ 4 ∧ i ≤ 12 - (bits m).length ∧
        need (bits m).length ((bits m).length + i) ≤ 19 then
      (if i = 0 then [] else [neg (var 12 m (12 - (bits m).length - 1) (i - 1))]) ++
        [neg (var 11 m 18 (need (bits m).length ((bits m).length + i) - 1))] else []
  -- no three sets of an earlier type `i`, arrangement `k`; the pairs are `m1 m2 m3`
  | 18 => if m < 4096 ∧ i < cs ∧ i < 17 ∧ k < 6 then
      match bits m with
      | [a, b, c] =>
        let s := perm k (typ i).1 (typ i).2.1 (typ i).2.2.1
        notSize (2 ^ a + 2 ^ b) s.1 ++ notSize (2 ^ a + 2 ^ c) s.2.1 ++
          notSize (2 ^ b + 2 ^ c) s.2.2 ++
          (if (typ i).2.2.2 = 0 then [] else [neg (var 10 m 18 ((typ i).2.2.2 - 1))]) ++
          [pos (var 10 m 18 (typ i).2.2.2)]
      | _ => []
    else []
  -- the three fixed sets
  | 19 => if m < 3 ∧ i < 19 then
      [cond (canon cs m i) (pos (var 0 m i 0)) (neg (var 0 m i 0))] else []
  -- lexicographic order
  | 20 => if m < 34 ∧ ln cs m ≠ 0 then [pos (var 5 m 0 0)] else []
  | 21 => if m < 34 ∧ i < ln cs m then
      [neg (var 5 m i 0), pos (vu m i), neg (vv m i)] else []
  | 22 => if m < 34 ∧ i < ln cs m then
      [neg (var 5 m i 0), neg (vu m i), neg (vv m i), pos (var 5 m (i + 1) 0)] else []
  | 23 => if m < 34 ∧ i < ln cs m then
      [neg (var 5 m i 0), pos (vu m i), pos (vv m i), pos (var 5 m (i + 1) 0)] else []
  | _ => []

def gen (cs tg : ℕ) : List ℕ :=
  genOf cs (tg % 32) (tg / 32 % 32768) (tg / 1048576 % 256) (tg / 268435456)

/-! ### The semantics of a counterexample -/

/-- the number of sets contained in the union of the sets of `m`, outside `m` -/
def insN (x : ℕ → ℕ → Bool) (m : ℕ) : ℕ :=
  ((List.range 12).filter fun w => !m.testBit w).countP fun w =>
    (List.range 19).all fun p => !x w p || (bits m).any fun v => x v p

structure Model (cs : ℕ) where
  x : ℕ → ℕ → Bool
  cs_lt : cs < 17
  size : ∀ v < 12, (List.range 19).countP (fun p => x v p) = 4
  deg : ∀ p < 19, (List.range 12).countP (fun v => x v p) ≤ 5
  meet : ∀ v < 12, ∀ w < 12, v ≠ w → ∃ p < 19, x v p = true ∧ x w p = true
  distinct : ∀ v < 12, ∀ w < 12, v ≠ w →
    (List.range 19).countP (fun p => x v p && x w p) ≤ 3
  nored : ∀ m < 4096, 2 ≤ (bits m).length → (bits m).length ≤ 4 →
    15 * ((bits m).length + insN x m) +
      17 * (List.range 19).countP (fun p => (bits m).any fun v => x v p) < 84 * (bits m).length
  excl : ∀ a b c, a < b → b < c → c < 12 → ∀ j < cs, ∀ k < 6,
    ((List.range 19).countP (fun p => x a p && x b p),
      (List.range 19).countP (fun p => x a p && x c p),
      (List.range 19).countP (fun p => x b p && x c p)) =
        perm k (typ j).1 (typ j).2.1 (typ j).2.2.1 →
    (List.range 19).countP (fun p => x a p && x b p && x c p) ≠ (typ j).2.2.2
  fixed : ∀ v < 3, ∀ p < 19, x v p = canon cs v p
  rowLex : ∀ v, 3 ≤ v → v < 11 → ∀ p < 19,
    (∀ q < p, x v q = x (v + 1) q) → x (v + 1) p = true → x v p = true
  colLex : ∀ p < 18, (∀ v < 3, canon cs v p = canon cs v (p + 1)) → ∀ v < 12,
    (∀ w < v, x w p = x w (p + 1)) → x v (p + 1) = true → x v p = true

variable {cs : ℕ} (M : Model cs)

def Model.inter (m p : ℕ) : Bool := (bits m).all fun v => M.x v p
def Model.union (m p : ℕ) : Bool := (bits m).any fun v => M.x v p
def Model.outp (m w p : ℕ) : Bool := M.x w p && !M.union m p
def Model.cont (m w : ℕ) : Bool := (List.range 19).all fun p => !M.x w p || M.union m p
def Model.chain (c i : ℕ) : Bool :=
  decide (∀ j < i, (if c < 16 then M.x c j else M.x j (c - 16))
    = (if c < 16 then M.x (c + 1) j else M.x j (c - 16 + 1)))

/-- the value of the variables that are not counters -/
def Model.low (v : ℕ) : Bool :=
  let m := v / 16 % 4096
  let i := v / 65536 % 256
  let k := v / 16777216
  match v % 16 with
  | 0 => M.x m i
  | 1 => M.inter m i
  | 2 => M.union m i
  | 3 => M.outp m i k
  | 4 => M.cont m i
  | 5 => M.chain m i
  | _ => false

def Model.count (f m i k : ℕ) : Bool := decide (k + 1 ≤ ((base f m).take (i + 1)).countP M.low)

/-- The assignment given by a model. -/
def Model.a (v : ℕ) : Bool :=
  if v % 16 < 8 then M.low v
  else M.count (v % 16 - 8) (v / 16 % 4096) (v / 65536 % 256) (v / 16777216)

theorem litVal_pos (a : ℕ → Bool) (v : ℕ) : litVal a (pos v) = a v := by
  simp [litVal, pos]

theorem litVal_neg (a : ℕ → Bool) (v : ℕ) : litVal a (neg v) = !a v := by
  have h1 : (2 * v + 1) % 2 = 1 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  simp [litVal, neg, h1, h2]

theorem var_dec {ty m i k : ℕ} (ht : ty < 16) (hm : m < 4096) (hi : i < 256) :
    var ty m i k % 16 = ty ∧ var ty m i k / 16 % 4096 = m ∧
      var ty m i k / 65536 % 256 = i ∧ var ty m i k / 16777216 = k := by
  unfold var
  omega

theorem var_mod {ty m i k : ℕ} (ht : ty < 16) : var ty m i k % 16 = ty := by
  unfold var
  omega

theorem Model.a_of_mod {v : ℕ} (h : v % 16 < 8) : M.a v = M.low v := by
  rw [Model.a, if_pos h]

theorem Model.low_x {v p : ℕ} (hm : v < 4096) (hi : p < 256) :
    M.low (var 0 v p 0) = M.x v p := by
  obtain ⟨h1, h2, h3, h4⟩ := var_dec (ty := 0) (k := 0) (by omega) hm hi
  unfold Model.low
  rw [h1, h2, h3, h4]
  rfl

theorem Model.a_x {v p : ℕ} (hm : v < 4096) (hi : p < 256) :
    M.a (var 0 v p 0) = M.x v p := by
  rw [M.a_of_mod (by rw [var_mod (by omega)]; omega), M.low_x hm hi]

theorem Model.low_inter {m p : ℕ} (hm : m < 4096) (hi : p < 256) :
    M.low (var 1 m p 0) = M.inter m p := by
  obtain ⟨h1, h2, h3, h4⟩ := var_dec (ty := 1) (k := 0) (by omega) hm hi
  unfold Model.low
  rw [h1, h2, h3, h4]
  rfl

theorem Model.a_inter {m p : ℕ} (hm : m < 4096) (hi : p < 256) :
    M.a (var 1 m p 0) = M.inter m p := by
  rw [M.a_of_mod (by rw [var_mod (by omega)]; omega), M.low_inter hm hi]

theorem Model.low_union {m p : ℕ} (hm : m < 4096) (hi : p < 256) :
    M.low (var 2 m p 0) = M.union m p := by
  obtain ⟨h1, h2, h3, h4⟩ := var_dec (ty := 2) (k := 0) (by omega) hm hi
  unfold Model.low
  rw [h1, h2, h3, h4]
  rfl

theorem Model.a_union {m p : ℕ} (hm : m < 4096) (hi : p < 256) :
    M.a (var 2 m p 0) = M.union m p := by
  rw [M.a_of_mod (by rw [var_mod (by omega)]; omega), M.low_union hm hi]

theorem Model.low_outp {m w p : ℕ} (hm : m < 4096) (hi : w < 256) :
    M.low (var 3 m w p) = M.outp m w p := by
  obtain ⟨h1, h2, h3, h4⟩ := var_dec (ty := 3) (k := p) (by omega) hm hi
  unfold Model.low
  rw [h1, h2, h3, h4]
  rfl

theorem Model.a_outp {m w p : ℕ} (hm : m < 4096) (hi : w < 256) :
    M.a (var 3 m w p) = M.outp m w p := by
  rw [M.a_of_mod (by rw [var_mod (by omega)]; omega), M.low_outp hm hi]

theorem Model.low_cont {m w : ℕ} (hm : m < 4096) (hi : w < 256) :
    M.low (var 4 m w 0) = M.cont m w := by
  obtain ⟨h1, h2, h3, h4⟩ := var_dec (ty := 4) (k := 0) (by omega) hm hi
  unfold Model.low
  rw [h1, h2, h3, h4]
  rfl

theorem Model.a_cont {m w : ℕ} (hm : m < 4096) (hi : w < 256) :
    M.a (var 4 m w 0) = M.cont m w := by
  rw [M.a_of_mod (by rw [var_mod (by omega)]; omega), M.low_cont hm hi]

theorem Model.low_chain {c i : ℕ} (hm : c < 4096) (hi : i < 256) :
    M.low (var 5 c i 0) = M.chain c i := by
  obtain ⟨h1, h2, h3, h4⟩ := var_dec (ty := 5) (k := 0) (by omega) hm hi
  unfold Model.low
  rw [h1, h2, h3, h4]
  rfl

theorem Model.a_chain {c i : ℕ} (hm : c < 4096) (hi : i < 256) :
    M.a (var 5 c i 0) = M.chain c i := by
  rw [M.a_of_mod (by rw [var_mod (by omega)]; omega), M.low_chain hm hi]

theorem Model.a_count {f m i k : ℕ} (hf : f < 8) (hm : m < 4096) (hi : i < 256) :
    M.a (var (8 + f) m i k) = M.count f m i k := by
  obtain ⟨h1, h2, h3, h4⟩ := var_dec (k := k) (show 8 + f < 16 by omega) hm hi
  rw [Model.a, h1, h2, h3, h4, if_neg (by omega), show 8 + f - 8 = f by omega]

theorem mem_bits {m v : ℕ} (h : v ∈ bits m) : v < 12 := by
  unfold bits at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem length_base (f m : ℕ) : (base f m).length ≤ 19 := by
  unfold base
  split
  · simp
  · simp
  · simp
  · simp
  · rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  · simp

theorem Model.a_base {f m l : ℕ} (h : l ∈ base f m) : M.a l = M.low l := by
  refine M.a_of_mod ?_
  unfold base at h
  split at h
  all_goals first
    | (obtain ⟨j, -, rfl⟩ := List.mem_map.mp h; rw [var_mod (by omega)]; omega)
    | simp at h

theorem Model.count_succ {f m i : ℕ} (h : i < (base f m).length) :
    ((base f m).take (i + 1)).countP M.low
      = ((base f m).take i).countP M.low + (if M.low ((base f m).getD i 0) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem h, List.countP_append, List.getD_eq_getElem _ _ h]
  simp [List.countP_cons]

/-- the whole list is counted by the last column -/
theorem Model.count_last (f m k : ℕ) {n : ℕ} (h : (base f m).length = n) (hn : 1 ≤ n) :
    M.count f m (n - 1) k = decide (k + 1 ≤ (base f m).countP M.low) := by
  rw [Model.count, List.take_of_length_le (by omega)]

theorem Model.n_size (v : ℕ) (hv : v < 12) : (base 0 v).countP M.low = 4 := by
  rw [← M.size v hv, base, List.countP_map]
  apply List.countP_congr
  intro p hp
  rw [List.mem_range] at hp
  simp [M.low_x (show v < 4096 by omega) (show p < 256 by omega)]

theorem Model.n_deg (p : ℕ) (hp : p < 19) : (base 1 p).countP M.low ≤ 5 := by
  refine le_trans (le_of_eq ?_) (M.deg p hp)
  rw [base, List.countP_map]
  apply List.countP_congr
  intro v hv
  rw [List.mem_range] at hv
  simp [M.low_x (show v < 4096 by omega) (show p < 256 by omega)]

theorem Model.n_inter (m : ℕ) (hm : m < 4096) :
    (base 2 m).countP M.low = (List.range 19).countP (M.inter m) := by
  rw [base, List.countP_map]
  apply List.countP_congr
  intro p hp
  rw [List.mem_range] at hp
  simp [M.low_inter hm (show p < 256 by omega)]

theorem Model.n_union (m : ℕ) (hm : m < 4096) :
    (base 3 m).countP M.low = (List.range 19).countP (M.union m) := by
  rw [base, List.countP_map]
  apply List.countP_congr
  intro p hp
  rw [List.mem_range] at hp
  simp [M.low_union hm (show p < 256 by omega)]

theorem Model.n_ins (m : ℕ) (hm : m < 4096) : (base 4 m).countP M.low = insN M.x m := by
  rw [base, List.countP_map, insN]
  apply List.countP_congr
  intro w hw
  have := List.mem_range.mp (List.mem_filter.mp hw).1
  simp only [Function.comp_apply, M.low_cont hm (show w < 256 by omega)]
  rfl

theorem length_ins : ∀ m < 4096, (bits m).length ≤ 4 →
    ((List.range 12).filter fun w => !m.testBit w).length = 12 - (bits m).length := by
  intro m _ _
  have h := List.length_eq_length_filter_add (l := List.range 12) (fun w => m.testBit w)
  rw [List.length_range] at h
  unfold bits
  omega

theorem pair_bits {a b : ℕ} (hab : a < b) (hb : b < 12) :
    bits (2 ^ a + 2 ^ b) = [a, b] ∧ 2 ^ a + 2 ^ b < 4096 := by
  have key : ∀ b < 12, ∀ a < b, bits (2 ^ a + 2 ^ b) = [a, b] ∧ 2 ^ a + 2 ^ b < 4096 := by
    decide +kernel
  exact key b hb a hab

theorem pairs_of_bits {m : ℕ} (hm : (bits m).length = 2) :
    ∃ v w, v < w ∧ w < 12 ∧ bits m = [v, w] := by
  have hnd : (bits m).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  match h : bits m, hm with
  | [v, w], _ =>
    rw [h] at hnd
    refine ⟨v, w, by simpa using hnd, mem_bits (m := m) (by rw [h]; simp), rfl⟩

theorem sat_of {a : ℕ → Bool} {l : List ℕ} (x : ℕ) (hx : x ∈ l) (h : litVal a x = true) :
    ∃ y ∈ l, litVal a y = true := ⟨x, hx, h⟩

/-- a clause `l` with a literal that is true -/
def SatL (a : ℕ → Bool) (l : List ℕ) : Prop := ∃ y ∈ l, litVal a y = true

theorem Model.sat_notSize {m s : ℕ} (hm : m < 4096)
    (h : (List.range 19).countP (M.inter m) ≠ s) (hs : 1 ≤ s) (hs3 : s ≤ 3)
    (h3 : (List.range 19).countP (M.inter m) ≤ 3) : SatL M.a (notSize m s) := by
  have c : ∀ k, M.a (var 10 m 18 k) = decide (k + 1 ≤ (List.range 19).countP (M.inter m)) := by
    intro k
    rw [show (10 : ℕ) = 8 + 2 by rfl, M.a_count (by omega) hm (by omega),
      M.count_last 2 m k (n := 19) (by simp [base]) (by omega), M.n_inter m hm]
  by_cases hlt : (List.range 19).countP (M.inter m) < s
  · refine ⟨_, List.mem_cons_self, ?_⟩
    rw [litVal_neg, c, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · have hs2 : s < 3 := by omega
    refine ⟨pos (var 10 m 18 s), by simp [notSize, hs2], ?_⟩
    rw [litVal_pos, c, decide_eq_true_eq]
    omega

theorem SatL.left {a : ℕ → Bool} {l r : List ℕ} (h : SatL a l) : SatL a (l ++ r) := by
  obtain ⟨y, hy, hv⟩ := h
  exact ⟨y, List.mem_append_left _ hy, hv⟩

theorem SatL.right {a : ℕ → Bool} {l r : List ℕ} (h : SatL a r) : SatL a (l ++ r) := by
  obtain ⟨y, hy, hv⟩ := h
  exact ⟨y, List.mem_append_right _ hy, hv⟩

theorem typ_bounds : ∀ j < 17, 1 ≤ (typ j).1 ∧ (typ j).1 ≤ 3 ∧ 1 ≤ (typ j).2.1 ∧
    (typ j).2.1 ≤ 3 ∧ 1 ≤ (typ j).2.2.1 ∧ (typ j).2.2.1 ≤ 3 ∧ (typ j).2.2.2 ≤ 3 := by
  decide

theorem Model.inter_two {m v w : ℕ} (h : bits m = [v, w]) :
    M.inter m = fun p => M.x v p && M.x w p := by
  funext p
  simp [Model.inter, h]

theorem Model.lex_vars {c i : ℕ} (hc : c < 34) (hi : i < ln cs c) :
    i < 19 ∧ M.a (vu c i) = (if c < 16 then M.x c i else M.x i (c - 16)) ∧
      M.a (vv c i) = (if c < 16 then M.x (c + 1) i else M.x i (c - 16 + 1)) := by
  unfold ln at hi
  unfold vu vv
  by_cases h : c < 16
  · rw [if_pos h] at hi
    split at hi
    · simp only [if_pos h]
      exact ⟨hi, M.a_x (by omega) (by omega), M.a_x (by omega) (by omega)⟩
    · omega
  · rw [if_neg h] at hi
    split at hi
    · simp only [if_neg h]
      exact ⟨by omega, M.a_x (by omega) (by omega), M.a_x (by omega) (by omega)⟩
    · omega

theorem Model.lex_le {c i : ℕ} (hc : c < 34) (hi : i < ln cs c) (he : M.chain c i = true)
    (hv : (if c < 16 then M.x (c + 1) i else M.x i (c - 16 + 1)) = true) :
    (if c < 16 then M.x c i else M.x i (c - 16)) = true := by
  rw [Model.chain, decide_eq_true_eq] at he
  unfold ln at hi
  by_cases h : c < 16
  · rw [if_pos h] at hi hv ⊢
    split at hi
    swap
    · omega
    rename_i h'
    refine M.rowLex c h'.1 h'.2 i hi (fun q hq => ?_) hv
    have := he q hq
    rwa [if_pos h, if_pos h] at this
  · rw [if_neg h] at hi hv ⊢
    split at hi
    swap
    · omega
    rename_i h'
    obtain ⟨hp, h0, h1, h2⟩ := h'
    refine M.colLex (c - 16) hp (fun v hv3 => ?_) i hi (fun w hw => ?_) hv
    · match v, hv3 with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
    · have := he w hw
      rwa [if_neg h, if_neg h] at this

theorem Model.chain_succ {c i : ℕ} (he : M.chain c i = true)
    (h : (if c < 16 then M.x c i else M.x i (c - 16))
      = (if c < 16 then M.x (c + 1) i else M.x i (c - 16 + 1))) : M.chain c (i + 1) = true := by
  rw [Model.chain, decide_eq_true_eq] at he ⊢
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
  · exact he j h'
  · rw [h']; exact h

/-! ### Soundness of every clause -/

theorem Model.gen_sound (kind m i k : ℕ) (hne : genOf cs kind m i k ≠ []) :
    SatL M.a (genOf cs kind m i k) := by
  unfold SatL
  revert hne
  unfold genOf
  split
  · -- 0
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi, hk⟩ := h
    have hk12 := mem_bits hk
    by_cases hx : M.x k i = true
    · exact ⟨pos (var 0 k i 0), by simp, by rw [litVal_pos, M.a_x (by omega) (by omega)]; exact hx⟩
    refine ⟨neg (var 1 m i 0), by simp, ?_⟩
    rw [litVal_neg, M.a_inter hm (by omega), Bool.not_eq_true', Model.inter, List.all_eq_false]
    exact ⟨k, hk, hx⟩
  · -- 1
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi⟩ := h
    by_cases hx : M.inter m i = true
    · exact ⟨pos (var 1 m i 0), by simp, by rw [litVal_pos, M.a_inter hm (by omega)]; exact hx⟩
    rw [Bool.not_eq_true, Model.inter, List.all_eq_false] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have := mem_bits hv
    refine ⟨neg (var 0 v i 0), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
    rw [litVal_neg, M.a_x (by omega) (by omega)]
    simpa using hxv
  · -- 2
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi, hk⟩ := h
    have hk12 := mem_bits hk
    by_cases hx : M.x k i = true
    swap
    · exact ⟨neg (var 0 k i 0), by simp, by
        rw [litVal_neg, M.a_x (by omega) (by omega)]; simpa using hx⟩
    refine ⟨pos (var 2 m i 0), by simp, ?_⟩
    rw [litVal_pos, M.a_union hm (by omega), Model.union, List.any_eq_true]
    exact ⟨k, hk, hx⟩
  · -- 3
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi⟩ := h
    by_cases hx : M.union m i = true
    swap
    · exact ⟨neg (var 2 m i 0), by simp, by
        rw [litVal_neg, M.a_union hm (by omega)]; simpa using hx⟩
    rw [Model.union, List.any_eq_true] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have := mem_bits hv
    refine ⟨pos (var 0 v i 0), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
    rw [litVal_pos, M.a_x (by omega) (by omega)]
    exact hxv
  · -- 4
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi, hk⟩ := h
    by_cases hx : M.x i k = true
    · exact ⟨pos (var 0 i k 0), by simp, by rw [litVal_pos, M.a_x (by omega) (by omega)]; exact hx⟩
    refine ⟨neg (var 3 m i k), by simp, ?_⟩
    rw [litVal_neg, M.a_outp hm (by omega), Model.outp]
    simp [hx]
  · -- 5
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi, hk⟩ := h
    by_cases hx : M.union m k = true
    swap
    · exact ⟨neg (var 2 m k 0), by simp, by
        rw [litVal_neg, M.a_union hm (by omega)]; simpa using hx⟩
    refine ⟨neg (var 3 m i k), by simp, ?_⟩
    rw [litVal_neg, M.a_outp hm (by omega), Model.outp, hx]
    simp
  · -- 6
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi, hk⟩ := h
    by_cases hx : M.x i k = true
    swap
    · exact ⟨neg (var 0 i k 0), by simp, by
        rw [litVal_neg, M.a_x (by omega) (by omega)]; simpa using hx⟩
    by_cases hu : M.union m k = true
    · exact ⟨pos (var 2 m k 0), by simp, by rw [litVal_pos, M.a_union hm (by omega)]; exact hu⟩
    refine ⟨pos (var 3 m i k), by simp, ?_⟩
    rw [litVal_pos, M.a_outp hm (by omega), Model.outp]
    simp [hx, hu]
  · -- 7
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi⟩ := h
    by_cases hc : M.cont m i = true
    · exact ⟨pos (var 4 m i 0), by simp, by rw [litVal_pos, M.a_cont hm (by omega)]; exact hc⟩
    rw [Bool.not_eq_true, Model.cont, List.all_eq_false] at hc
    obtain ⟨p, hp, hpx⟩ := hc
    rw [List.mem_range] at hp
    rw [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hpx
    obtain ⟨hx, hu⟩ := hpx
    refine ⟨pos (var 3 m i p), List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩), ?_⟩
    rw [litVal_pos, M.a_outp hm (by omega), Model.outp]
    simp [hx, hu]
  · -- 8 : the count does not decrease
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi1, hil, hk⟩ := h
    have h19 := length_base (m % 8) (m / 8)
    have hf : m % 8 < 8 := by omega
    have hs := M.count_succ hil
    by_cases hc : M.count (m % 8) (m / 8) (i - 1) k = true
    swap
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rw [litVal_neg, M.a_count hf hm (by omega)]
      simpa using hc
    refine ⟨pos (var (8 + m % 8) (m / 8) i k), by simp, ?_⟩
    rw [litVal_pos, M.a_count hf hm (by omega)]
    simp only [Model.count, show i - 1 + 1 = i by omega, decide_eq_true_eq] at hc ⊢
    omega
  · -- 9
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hil, hk, hk0⟩ := h
    have h19 := length_base (m % 8) (m / 8)
    have hf : m % 8 < 8 := by omega
    have hs := M.count_succ hil
    have hl : M.a ((base (m % 8) (m / 8)).getD i 0) = M.low ((base (m % 8) (m / 8)).getD i 0) := by
      refine M.a_base (f := m % 8) (m := m / 8) ?_
      rw [List.getD_eq_getElem _ _ hil]
      exact List.getElem_mem hil
    by_cases hx : M.low ((base (m % 8) (m / 8)).getD i 0) = true
    swap
    · exact ⟨_, List.mem_cons_self, by rw [litVal_neg, hl]; simpa using hx⟩
    rw [if_pos hx] at hs
    by_cases hk1 : k = 0
    · refine ⟨pos (var (8 + m % 8) (m / 8) i k), by simp, ?_⟩
      rw [litVal_pos, M.a_count hf hm (by omega)]
      simp only [Model.count, decide_eq_true_eq]
      omega
    have hi1 : 1 ≤ i := by omega
    by_cases hprev : M.count (m % 8) (m / 8) (i - 1) (k - 1) = true
    · refine ⟨pos (var (8 + m % 8) (m / 8) i k), by simp, ?_⟩
      rw [litVal_pos, M.a_count hf hm (by omega)]
      simp only [Model.count, show i - 1 + 1 = i by omega, decide_eq_true_eq] at hprev ⊢
      omega
    · refine ⟨neg (var (8 + m % 8) (m / 8) (i - 1) (k - 1)), by simp [hk1], ?_⟩
      rw [litVal_neg, M.a_count hf hm (by omega)]
      simpa using hprev
  · -- 10
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hil, hk⟩ := h
    have h19 := length_base (m % 8) (m / 8)
    have hf : m % 8 < 8 := by omega
    have hs := M.count_succ hil
    have hl : M.a ((base (m % 8) (m / 8)).getD i 0) = M.low ((base (m % 8) (m / 8)).getD i 0) := by
      refine M.a_base (f := m % 8) (m := m / 8) ?_
      rw [List.getD_eq_getElem _ _ hil]
      exact List.getElem_mem hil
    by_cases hcur : M.count (m % 8) (m / 8) i k = true
    swap
    · exact ⟨_, List.mem_cons_self, by
        rw [litVal_neg, M.a_count hf hm (by omega)]; simpa using hcur⟩
    by_cases hx : M.low ((base (m % 8) (m / 8)).getD i 0) = true
    · exact ⟨pos ((base (m % 8) (m / 8)).getD i 0), by simp, by rw [litVal_pos, hl]; exact hx⟩
    rw [if_neg hx] at hs
    simp only [Model.count, decide_eq_true_eq] at hcur
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      simp only [Nat.zero_add, List.take_zero, List.countP_nil] at hs hcur
      omega
    refine ⟨pos (var (8 + m % 8) (m / 8) (i - 1) k), by simp [hi0], ?_⟩
    rw [litVal_pos, M.a_count hf hm (by omega)]
    simp only [Model.count, show i - 1 + 1 = i by omega, decide_eq_true_eq]
    omega
  · -- 11
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hil, hk, hk1⟩ := h
    have h19 := length_base (m % 8) (m / 8)
    have hf : m % 8 < 8 := by omega
    have hs := M.count_succ hil
    by_cases hcur : M.count (m % 8) (m / 8) i k = true
    swap
    · exact ⟨_, List.mem_cons_self, by
        rw [litVal_neg, M.a_count hf hm (by omega)]; simpa using hcur⟩
    simp only [Model.count, decide_eq_true_eq] at hcur
    have hle : ((base (m % 8) (m / 8)).take 1).countP M.low ≤ 1 :=
      le_trans List.countP_le_length (by simp)
    have hle' : (if M.low ((base (m % 8) (m / 8)).getD i 0) then 1 else 0) ≤ 1 := by
      split <;> omega
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      simp only [Nat.zero_add] at hcur
      omega
    refine ⟨pos (var (8 + m % 8) (m / 8) (i - 1) (k - 1)), by simp [hi0], ?_⟩
    rw [litVal_pos, M.a_count hf hm (by omega)]
    simp only [Model.count, show i - 1 + 1 = i by omega, decide_eq_true_eq]
    omega
  · -- 12
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_pos, show (8 : ℕ) = 8 + 0 by rfl, M.a_count (by omega) (by omega) (by omega),
      M.count_last 0 m 3 (n := 19) (by simp [base]) (by omega), M.n_size m h]
    rfl
  · -- 13
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_neg, show (8 : ℕ) = 8 + 0 by rfl, M.a_count (by omega) (by omega) (by omega),
      M.count_last 0 m 4 (n := 19) (by simp [base]) (by omega), M.n_size m h]
    rfl
  · -- 14
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_neg, show (9 : ℕ) = 8 + 1 by rfl, M.a_count (by omega) (by omega) (by omega),
      M.count_last 1 m 5 (n := 12) (by simp [base]) (by omega), Bool.not_eq_true',
      decide_eq_false_iff_not]
    have := M.n_deg m h
    omega
  · -- 15
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, h2⟩ := h
    obtain ⟨v, w, hvw, hw, hb⟩ := pairs_of_bits h2
    obtain ⟨p, hp, h1, h2'⟩ := M.meet v (by omega) w hw (by omega)
    refine ⟨pos (var 1 m p 0), List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩, ?_⟩
    rw [litVal_pos, M.a_inter hm (by omega), M.inter_two hb]
    simp [h1, h2']
  · -- 16
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, h2⟩ := h
    obtain ⟨v, w, hvw, hw, hb⟩ := pairs_of_bits h2
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_neg, show (10 : ℕ) = 8 + 2 by rfl, M.a_count (by omega) hm (by omega),
      M.count_last 2 m 3 (n := 19) (by simp [base]) (by omega), M.n_inter m hm, M.inter_two hb,
      Bool.not_eq_true', decide_eq_false_iff_not]
    have := M.distinct v (by omega) w hw (by omega)
    omega
  · -- 17
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, h2, h4, hi, hn⟩ := h
    have hlen : (base 4 m).length = 12 - (bits m).length := by
      rw [base, List.length_map]; exact length_ins m hm h4
    have hu : M.a (var 11 m 18 (need (bits m).length ((bits m).length + i) - 1))
        = decide (need (bits m).length ((bits m).length + i)
            ≤ (List.range 19).countP (M.union m)) := by
      have h1 : 1 ≤ need (bits m).length ((bits m).length + i) := le_max_right _ _
      rw [show (11 : ℕ) = 8 + 3 by rfl, M.a_count (by omega) hm (by omega),
        M.count_last 3 m _ (n := 19) (by simp [base]) (by omega), M.n_union m hm,
        Nat.sub_add_cancel h1]
    have hc : i ≠ 0 → M.a (var 12 m (12 - (bits m).length - 1) (i - 1))
        = decide (i ≤ insN M.x m) := by
      intro hi0
      rw [show (12 : ℕ) = 8 + 4 by rfl, M.a_count (by omega) hm (by omega),
        M.count_last 4 m _ (n := 12 - (bits m).length) hlen (by omega), M.n_ins m hm,
        Nat.sub_add_cancel (by omega : 1 ≤ i)]
    have hred := M.nored m hm h2 h4
    change 15 * ((bits m).length + insN M.x m) +
      17 * (List.range 19).countP (M.union m) < 84 * (bits m).length at hred
    by_cases hlt : (List.range 19).countP (M.union m)
        < need (bits m).length ((bits m).length + i)
    · refine ⟨neg (var 11 m 18 (need (bits m).length ((bits m).length + i) - 1)), by simp, ?_⟩
      rw [litVal_neg, hu, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    have hins : insN M.x m < i := by
      by_contra hge
      unfold need at hlt
      omega
    have hi0 : i ≠ 0 := by omega
    refine ⟨neg (var 12 m (12 - (bits m).length - 1) (i - 1)), by simp [hi0], ?_⟩
    rw [litVal_neg, hc hi0, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · -- 18
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    obtain ⟨hm, hi, hi17, hk⟩ := h
    split
    swap
    · exact fun h => absurd rfl h
    rename_i a b c hb
    intro _
    have hnd : (bits m).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rw [hb] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hab : a < b := hnd.1 b (Or.inl rfl)
    have hbc : b < c := hnd.2.1 c rfl
    have hc12 : c < 12 := mem_bits (m := m) (by rw [hb]; simp)
    obtain ⟨p1, q1⟩ := pair_bits hab (by omega)
    obtain ⟨p2, q2⟩ := pair_bits (show a < c by omega) hc12
    obtain ⟨p3, q3⟩ := pair_bits hbc hc12
    have htri : M.inter m = fun p => M.x a p && M.x b p && M.x c p := by
      funext p; simp [Model.inter, hb, Bool.and_assoc]
    have hex := M.excl a b c hab hbc hc12 i hi k hk
    have d1 := M.distinct a (by omega) b (by omega) (by omega)
    have d2 := M.distinct a (by omega) c hc12 (by omega)
    have d3 := M.distinct b (by omega) c hc12 (by omega)
    have hs : (1 ≤ (perm k (typ i).1 (typ i).2.1 (typ i).2.2.1).1 ∧
          (perm k (typ i).1 (typ i).2.1 (typ i).2.2.1).1 ≤ 3) ∧
        (1 ≤ (perm k (typ i).1 (typ i).2.1 (typ i).2.2.1).2.1 ∧
          (perm k (typ i).1 (typ i).2.1 (typ i).2.2.1).2.1 ≤ 3) ∧
        (1 ≤ (perm k (typ i).1 (typ i).2.1 (typ i).2.2.1).2.2 ∧
          (perm k (typ i).1 (typ i).2.1 (typ i).2.2.1).2.2 ≤ 3) := by
      have := typ_bounds i hi17
      match k, hk with
      | 0, _ => simp only [perm]; omega
      | 1, _ => simp only [perm]; omega
      | 2, _ => simp only [perm]; omega
      | 3, _ => simp only [perm]; omega
      | 4, _ => simp only [perm]; omega
      | 5, _ => simp only [perm]; omega
    have ht3 := (typ_bounds i hi17).2.2.2.2.2.2
    change SatL M.a _
    set s := perm k (typ i).1 (typ i).2.1 (typ i).2.2.1 with hsdef
    set t := (typ i).2.2.2 with htdef
    by_cases e1 : (List.range 19).countP (fun p => M.x a p && M.x b p) = s.1
    swap
    · refine (((M.sat_notSize q1 ?_ hs.1.1 hs.1.2 ?_).left).left).left.left
      · rw [M.inter_two p1]; exact e1
      · rw [M.inter_two p1]; exact d1
    by_cases e2 : (List.range 19).countP (fun p => M.x a p && M.x c p) = s.2.1
    swap
    · refine (((M.sat_notSize q2 ?_ hs.2.1.1 hs.2.1.2 ?_).right).left).left.left
      · rw [M.inter_two p2]; exact e2
      · rw [M.inter_two p2]; exact d2
    by_cases e3 : (List.range 19).countP (fun p => M.x b p && M.x c p) = s.2.2
    swap
    · refine ((M.sat_notSize q3 ?_ hs.2.2.1 hs.2.2.2 ?_).right).left.left
      · rw [M.inter_two p3]; exact e3
      · rw [M.inter_two p3]; exact d3
    have et := hex (by rw [e1, e2, e3])
    have cnt : ∀ j, M.a (var 10 m 18 j)
        = decide (j + 1 ≤ (List.range 19).countP (fun p => M.x a p && M.x b p && M.x c p)) := by
      intro j
      rw [show (10 : ℕ) = 8 + 2 by rfl, M.a_count (by omega) hm (by omega),
        M.count_last 2 m j (n := 19) (by simp [base]) (by omega), M.n_inter m hm, htri]
    by_cases hlt : (List.range 19).countP (fun p => M.x a p && M.x b p && M.x c p) < t
    · have ht0 : t ≠ 0 := by omega
      refine SatL.left (SatL.right ?_)
      refine ⟨neg (var 10 m 18 (t - 1)), by simp [ht0], ?_⟩
      rw [litVal_neg, cnt, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    · refine SatL.right ⟨pos (var 10 m 18 t), by simp, ?_⟩
      rw [litVal_pos, cnt, decide_eq_true_eq]
      omega
  · -- 19
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi⟩ := h
    have hx := M.fixed m hm i hi
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    cases hc : canon cs m i
    · rw [cond_false, litVal_neg, M.a_x (by omega) (by omega), hx, hc]; rfl
    · rw [cond_true, litVal_pos, M.a_x (by omega) (by omega), hx, hc]
  · -- 20
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_pos, M.a_chain (by omega) (by omega)]
    simp [Model.chain]
  · -- 21
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi⟩ := h
    obtain ⟨hi19, hu, hv⟩ := M.lex_vars hm hi
    by_cases he : M.chain m i = true
    swap
    · exact ⟨_, List.mem_cons_self, by
        rw [litVal_neg, M.a_chain (by omega) (by omega)]; simpa using he⟩
    by_cases hvv : (if m < 16 then M.x (m + 1) i else M.x i (m - 16 + 1)) = true
    swap
    · exact ⟨neg (vv m i), by simp, by rw [litVal_neg, hv]; simpa using hvv⟩
    refine ⟨pos (vu m i), by simp, ?_⟩
    rw [litVal_pos, hu]
    exact M.lex_le hm hi he hvv
  · -- 22
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi⟩ := h
    obtain ⟨hi19, hu, hv⟩ := M.lex_vars hm hi
    by_cases he : M.chain m i = true
    swap
    · exact ⟨_, List.mem_cons_self, by
        rw [litVal_neg, M.a_chain (by omega) (by omega)]; simpa using he⟩
    by_cases huu : (if m < 16 then M.x m i else M.x i (m - 16)) = true
    swap
    · exact ⟨neg (vu m i), by simp, by rw [litVal_neg, hu]; simpa using huu⟩
    by_cases hvv : (if m < 16 then M.x (m + 1) i else M.x i (m - 16 + 1)) = true
    swap
    · exact ⟨neg (vv m i), by simp, by rw [litVal_neg, hv]; simpa using hvv⟩
    refine ⟨pos (var 5 m (i + 1) 0), by simp, ?_⟩
    rw [litVal_pos, M.a_chain (by omega) (by omega)]
    exact M.chain_succ he (by rw [huu, hvv])
  · -- 23
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hm, hi⟩ := h
    obtain ⟨hi19, hu, hv⟩ := M.lex_vars hm hi
    by_cases he : M.chain m i = true
    swap
    · exact ⟨_, List.mem_cons_self, by
        rw [litVal_neg, M.a_chain (by omega) (by omega)]; simpa using he⟩
    by_cases huu : (if m < 16 then M.x m i else M.x i (m - 16)) = true
    · exact ⟨pos (vu m i), by simp, by rw [litVal_pos, hu]; exact huu⟩
    by_cases hvv : (if m < 16 then M.x (m + 1) i else M.x i (m - 16 + 1)) = true
    · exact ⟨pos (vv m i), by simp, by rw [litVal_pos, hv]; exact hvv⟩
    refine ⟨pos (var 5 m (i + 1) 0), by simp, ?_⟩
    rw [litVal_pos, M.a_chain (by omega) (by omega)]
    exact M.chain_succ he (by rw [Bool.not_eq_true] at huu hvv; rw [huu, hvv])
  · exact fun h => absurd rfl h

/-- Every clause that is generated from a tag is satisfied. -/
theorem Model.good (tg : ℕ) : gen cs tg = [] ∨ SatL M.a (gen cs tg) := by
  by_cases h : gen cs tg = []
  · exact Or.inl h
  · exact Or.inr (M.gen_sound _ _ _ _ h)

end NT

/-
The clause encoding of a counterexample to `TraceHitting`, and its soundness.
`x p j` says that point `p` (of 14) lies in trace `j` (of `b`).
The traces are ordered by size (2's first), ties broken lexicographically, and the points
are ordered lexicographically.
-/
import Hypergraph5.TH.Check

namespace TH

/-- Size of trace `j` when there are `n2`, `n3`, `n4` traces of sizes 2, 3, 4. -/
def sz (n2 n3 n4 j : ℕ) : ℕ :=
  if j < n2 then 2 else if j < n2 + n3 then 3 else if j < n2 + n3 + n4 then 4 else 5

structure Par where
  b : ℕ
  k : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ

def Par.sz (P : Par) (j : ℕ) : ℕ := TH.sz P.n2 P.n3 P.n4 j

/-! ### Variables -/

def vx (p j : ℕ) : ℕ := p * 15 + j
def vs (c i k : ℕ) : ℕ := 210 + ((c * 24 + i) * 8 + k)
def vy (p q i : ℕ) : ℕ := 8466 + ((p * 14 + q) * 15 + i)
def ve (t k : ℕ) : ℕ := 11406 + (t * 16 + k)
def vz (r j : ℕ) : ℕ := 11870 + (r * 15 + j)

def pos (v : ℕ) : ℕ := 2 * v
def neg (v : ℕ) : ℕ := 2 * v + 1

/-! ### The counted literal lists: trace sizes, point degrees, point deficiencies -/

def cl (P : Par) (c : ℕ) : List ℕ :=
  if c < 15 then
    if c < P.b then (List.range 14).map (fun p => vx p c) else []
  else if c < 29 then (List.range P.b).map (fun j => vx (c - 15) j)
  else if c < 43 then
    (List.range P.b).flatMap (fun j => List.replicate (5 - P.sz j) (vx (c - 29) j))
  else []

def lo (P : Par) (c : ℕ) : ℕ := if c < 15 then P.sz c else if c < 29 then 4 else 0
def hi (P : Par) (c : ℕ) : ℕ := if c < 15 then P.sz c else if c < 29 then 4 else 3

/-! ### Decoding a set of at most `k` points from its rank -/

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def ch (n k : ℕ) : ℕ := if n < k then 0 else fact n / (fact k * fact (n - k))

def unrank : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, 0, _ => []
  | k + 1, c + 1, r =>
    if ch c (k + 1) ≤ r then c :: unrank k c (r - ch c (k + 1)) else unrank (k + 1) c r

theorem unrank_length : ∀ (c k r : ℕ), (unrank k c r).length ≤ k := by
  intro c
  induction c with
  | zero => intro k r; cases k <;> simp [unrank]
  | succ c ih =>
    intro k r
    cases k with
    | zero => simp [unrank]
    | succ k =>
      rw [unrank]
      split
      · simpa using ih k _
      · exact ih (k + 1) r

theorem unrank_lt : ∀ (c k r : ℕ), ∀ p ∈ unrank k c r, p < c := by
  intro c
  induction c with
  | zero => intro k r p hp; cases k <;> simp [unrank] at hp
  | succ c ih =>
    intro k r p hp
    cases k with
    | zero => simp [unrank] at hp
    | succ k =>
      rw [unrank] at hp
      split at hp
      · rcases List.mem_cons.mp hp with h | h
        · omega
        · have := ih _ _ p h; omega
      · have := ih _ _ p hp; omega

/-! ### Lexicographic chains -/

/-- Length of the two vectors compared by chain `t`; `0` if the chain does not exist. -/
def ln (P : Par) (t : ℕ) : ℕ :=
  if t < 15 then (if t + 1 < P.b ∧ P.sz t = P.sz (t + 1) then 14 else 0)
  else if t < 28 then P.b else 0

def vu (t m : ℕ) : ℕ := if t < 15 then vx m t else vx (t - 15) m
def vv (t m : ℕ) : ℕ := if t < 15 then vx m (t + 1) else vx (t - 15 + 1) m

/-! ### The clauses -/

/-- The clause with tag `kind, c, i, k`; `[]` if the tag is not meaningful. -/
def genOf (P : Par) (kind c i k : ℕ) : List ℕ :=
  match kind with
  | 0 => if 1 ≤ i ∧ i < (cl P c).length ∧ k < 8 then
      [neg (vs c (i - 1) k), pos (vs c i k)] else []
  | 1 => if i < (cl P c).length ∧ k < 8 ∧ (k = 0 ∨ 1 ≤ i) then
      neg ((cl P c).getD i 0) :: pos (vs c i k) ::
        (if k = 0 then [] else [neg (vs c (i - 1) (k - 1))]) else []
  | 2 => if i < (cl P c).length ∧ k < 8 then
      neg (vs c i k) :: pos ((cl P c).getD i 0) ::
        (if i = 0 then [] else [pos (vs c (i - 1) k)]) else []
  | 3 => if i < (cl P c).length ∧ k < 8 ∧ 1 ≤ k then
      neg (vs c i k) ::
        (if i = 0 then [] else [pos (vs c (i - 1) (k - 1)), pos (vs c (i - 1) k)]) else []
  | 4 => if (cl P c).length ≤ 24 ∧ (cl P c) ≠ [] ∧ 1 ≤ lo P c ∧ lo P c ≤ 8 then
      [pos (vs c ((cl P c).length - 1) (lo P c - 1))] else []
  | 5 => if (cl P c).length ≤ 24 ∧ (cl P c) ≠ [] ∧ hi P c < 8 then
      [neg (vs c ((cl P c).length - 1) (hi P c))] else []
  | 6 => if c < 14 ∧ i < 14 ∧ k < P.b ∧ P.b ≤ 15 then [neg (vy c i k), pos (vx c k)] else []
  | 7 => if c < 14 ∧ i < 14 ∧ k < P.b ∧ P.b ≤ 15 then [neg (vy c i k), pos (vx i k)] else []
  | 8 => if c < 14 ∧ i < 14 ∧ c ≠ i ∧ P.b ≤ 15 then
      (List.range P.b).map (fun j => pos (vy c i j)) else []
  | 9 => if ln P c ≠ 0 then [pos (ve c 0)] else []
  | 10 => if i < ln P c ∧ i < 15 then [neg (ve c i), pos (vu c i), neg (vv c i)] else []
  | 11 => if i < ln P c ∧ i < 15 then
      [neg (ve c i), neg (vu c i), neg (vv c i), pos (ve c (i + 1))] else []
  | 12 => if i < ln P c ∧ i < 15 then
      [neg (ve c i), pos (vu c i), pos (vv c i), pos (ve c (i + 1))] else []
  | 13 => if i < P.b ∧ P.b ≤ 15 ∧ k < (unrank P.k 14 c).length then
      [neg (vz c i), neg (vx ((unrank P.k 14 c).getD k 0) i)] else []
  | 14 => if P.b ≤ 15 then (List.range P.b).map (fun j => pos (vz c j)) else []
  | _ => []

def gen (P : Par) (tg : ℕ) : List ℕ :=
  genOf P (tg % 16) (tg / 16 % 4096) (tg / 65536 % 4096) (tg / 268435456)

/-! ### The semantics of a counterexample -/

structure Model (P : Par) where
  x : ℕ → ℕ → Bool
  b_le : P.b ≤ 15
  size : ∀ c < P.b, (List.range 14).countP (fun p => x p c) = P.sz c
  deg : ∀ p < 14, (List.range P.b).countP (fun j => x p j) = 4
  defc : ∀ p < 14,
    ((List.range P.b).flatMap (fun j => List.replicate (5 - P.sz j) j)).countP (fun j => x p j) ≤ 3
  cover : ∀ p < 14, ∀ q < 14, p ≠ q → ∃ i < P.b, x p i = true ∧ x q i = true
  colLex : ∀ t, t + 1 < P.b → P.sz t = P.sz (t + 1) → ∀ m < 14,
    (∀ m' < m, x m' t = x m' (t + 1)) → x m (t + 1) = true → x m t = true
  rowLex : ∀ p < 13, ∀ m < P.b,
    (∀ m' < m, x p m' = x (p + 1) m') → x (p + 1) m = true → x p m = true
  nohit : ∀ S : List ℕ, S.length ≤ P.k → (∀ p ∈ S, p < 14) →
    ∃ j < P.b, ∀ p ∈ S, x p j = false

variable {P : Par} (M : Model P)

def Model.xv (v : ℕ) : Bool := M.x (v / 15) (v % 15)

def Model.count (c i k : ℕ) : Bool := decide (k + 1 ≤ ((cl P c).take (i + 1)).countP M.xv)

def Model.chain (t k : ℕ) : Bool := decide (∀ m < k, M.xv (vu t m) = M.xv (vv t m))

/-- The assignment given by a model. -/
def Model.a (v : ℕ) : Bool :=
  if v < 210 then M.xv v
  else if v < 8466 then M.count ((v - 210) / 8 / 24) ((v - 210) / 8 % 24) ((v - 210) % 8)
  else if v < 11406 then
    M.x ((v - 8466) / 15 / 14) ((v - 8466) % 15) &&
      M.x ((v - 8466) / 15 % 14) ((v - 8466) % 15)
  else if v < 11870 then M.chain ((v - 11406) / 16) ((v - 11406) % 16)
  else (unrank P.k 14 ((v - 11870) / 15)).all (fun p => !M.x p ((v - 11870) % 15))

theorem litVal_pos (a : ℕ → Bool) (v : ℕ) : litVal a (pos v) = a v := by
  simp [litVal, pos]

theorem litVal_neg (a : ℕ → Bool) (v : ℕ) : litVal a (neg v) = !a v := by
  have h1 : (2 * v + 1) % 2 = 1 := by omega
  have h2 : (2 * v + 1) / 2 = v := by omega
  simp [litVal, neg, h1, h2]

theorem Model.a_x (v : ℕ) (h : v < 210) : M.a v = M.xv v := by simp [Model.a, h]

theorem Model.xv_vx (p j : ℕ) (hj : j < 15) : M.xv (vx p j) = M.x p j := by
  have h1 : (p * 15 + j) / 15 = p := by omega
  have h2 : (p * 15 + j) % 15 = j := by omega
  simp [Model.xv, vx, h1, h2]

theorem Model.a_vx (p j : ℕ) (hp : p < 14) (hj : j < 15) : M.a (vx p j) = M.x p j := by
  rw [M.a_x _ (by unfold vx; omega), M.xv_vx p j hj]

theorem Model.a_vs (c i k : ℕ) (hc : c < 43) (hi : i < 24) (hk : k < 8) :
    M.a (vs c i k) = M.count c i k := by
  have h0 : ¬ vs c i k < 210 := by unfold vs; omega
  have h1 : vs c i k < 8466 := by unfold vs; omega
  have h2 : (vs c i k - 210) / 8 / 24 = c := by unfold vs; omega
  have h3 : (vs c i k - 210) / 8 % 24 = i := by unfold vs; omega
  have h4 : (vs c i k - 210) % 8 = k := by unfold vs; omega
  rw [Model.a, if_neg h0, if_pos h1, h2, h3, h4]

theorem Model.a_vy (p q i : ℕ) (hp : p < 14) (hq : q < 14) (hi : i < 15) :
    M.a (vy p q i) = (M.x p i && M.x q i) := by
  have h0 : ¬ vy p q i < 210 := by unfold vy; omega
  have h0' : ¬ vy p q i < 8466 := by unfold vy; omega
  have h1 : vy p q i < 11406 := by unfold vy; omega
  have h2 : (vy p q i - 8466) / 15 / 14 = p := by unfold vy; omega
  have h3 : (vy p q i - 8466) / 15 % 14 = q := by unfold vy; omega
  have h4 : (vy p q i - 8466) % 15 = i := by unfold vy; omega
  rw [Model.a, if_neg h0, if_neg h0', if_pos h1, h2, h3, h4]

theorem Model.a_ve (t k : ℕ) (ht : t < 29) (hk : k < 16) : M.a (ve t k) = M.chain t k := by
  have h0 : ¬ ve t k < 210 := by unfold ve; omega
  have h0' : ¬ ve t k < 8466 := by unfold ve; omega
  have h0'' : ¬ ve t k < 11406 := by unfold ve; omega
  have h1 : ve t k < 11870 := by unfold ve; omega
  have h2 : (ve t k - 11406) / 16 = t := by unfold ve; omega
  have h3 : (ve t k - 11406) % 16 = k := by unfold ve; omega
  rw [Model.a, if_neg h0, if_neg h0', if_neg h0'', if_pos h1, h2, h3]

theorem Model.a_vz (r j : ℕ) (hj : j < 15) :
    M.a (vz r j) = (unrank P.k 14 r).all (fun p => !M.x p j) := by
  have h0 : ¬ vz r j < 210 := by unfold vz; omega
  have h0' : ¬ vz r j < 8466 := by unfold vz; omega
  have h0'' : ¬ vz r j < 11406 := by unfold vz; omega
  have h0''' : ¬ vz r j < 11870 := by unfold vz; omega
  have h2 : (vz r j - 11870) / 15 = r := by unfold vz; omega
  have h3 : (vz r j - 11870) % 15 = j := by unfold vz; omega
  rw [Model.a, if_neg h0, if_neg h0', if_neg h0'', if_neg h0''', h2, h3]

/-! ### Facts about the counted lists -/

theorem cl_lt_43 {c i : ℕ} (h : i < (cl P c).length) : c < 43 := by
  by_contra hc
  rw [cl, if_neg (by omega), if_neg (by omega), if_neg hc] at h
  simp at h

theorem length_flat (b : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ) :
    ((List.range b).flatMap (fun j => List.replicate (f j) (g j))).length
      = ((List.range b).map f).sum := by
  simp [List.length_flatMap]

theorem sum_defc (hb : P.b ≤ 15) (h5 : ((List.range P.b).map (fun j => 5 - P.sz j)).sum ≤ 24) :
    ∀ c, (cl P c).length ≤ 24 := by
  intro c
  unfold cl
  split
  · split
    · simp
    · simp
  split
  · simp; omega
  split
  · rw [length_flat]; exact h5
  · simp

theorem Model.sum_le (M : Model P) (hM : ∀ j, 2 ≤ P.sz j) :
    ((List.range P.b).map (fun j => 5 - P.sz j)).sum ≤ 45 := by
  have h1 := List.sum_le_card_nsmul ((List.range P.b).map (fun j => 5 - P.sz j)) 3 (by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    have := hM j
    omega)
  have := M.b_le
  simp at h1
  omega

theorem Model.lt_210 (M : Model P) {c i : ℕ} (h : i < (cl P c).length) : (cl P c).getD i 0 < 210 := by
  rw [List.getD_eq_getElem _ _ h]
  have hb := M.b_le
  have key : ∀ v ∈ cl P c, v < 210 := by
    intro v hv
    unfold cl at hv
    split at hv
    · split at hv
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        rw [List.mem_range] at hp
        unfold vx; omega
      · simp at hv
    split at hv
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_range] at hj
      unfold vx; omega
    split at hv
    · obtain ⟨j, hj, hv⟩ := List.mem_flatMap.mp hv
      rw [List.mem_range] at hj
      rw [List.eq_of_mem_replicate hv]
      unfold vx; omega
    · simp at hv
  exact key _ (List.getElem_mem h)

theorem Model.count_succ {c i : ℕ} (h : i < (cl P c).length) :
    ((cl P c).take (i + 1)).countP M.xv
      = ((cl P c).take i).countP M.xv + (if M.xv ((cl P c).getD i 0) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem h, List.countP_append, List.getD_eq_getElem _ _ h]
  simp [List.countP_cons]

/-- Every constraint holds in a model. -/
theorem Model.total (c : ℕ) (hc : cl P c ≠ []) :
    lo P c ≤ (cl P c).countP M.xv ∧ (cl P c).countP M.xv ≤ hi P c := by
  have hb := M.b_le
  by_cases h1 : c < 15
  · by_cases h2 : c < P.b
    · have e : (cl P c).countP M.xv = P.sz c := by
        rw [cl, if_pos h1, if_pos h2, List.countP_map, ← M.size c h2]
        apply List.countP_congr
        intro p _
        simp [M.xv_vx p c (by omega)]
      simp [lo, hi, h1, e]
    · exact absurd (by rw [cl, if_pos h1, if_neg h2]) hc
  by_cases h2 : c < 29
  · have e : (cl P c).countP M.xv = 4 := by
      rw [cl, if_neg h1, if_pos h2, List.countP_map, ← M.deg (c - 15) (by omega)]
      apply List.countP_congr
      intro j hj
      rw [List.mem_range] at hj
      simp [M.xv_vx (c - 15) j (by omega)]
    simp [lo, hi, h1, h2, e]
  by_cases h3 : c < 43
  · have e : (cl P c).countP M.xv
        = ((List.range P.b).flatMap (fun j => List.replicate (5 - P.sz j) j)).countP
            (fun j => M.x (c - 29) j) := by
      have : cl P c = ((List.range P.b).flatMap
          (fun j => List.replicate (5 - P.sz j) j)).map (fun j => vx (c - 29) j) := by
        rw [cl, if_neg h1, if_neg h2, if_pos h3, List.map_flatMap]
        simp
      rw [this, List.countP_map]
      apply List.countP_congr
      intro j hj
      obtain ⟨j', hj', hjr⟩ := List.mem_flatMap.mp hj
      rw [List.mem_range] at hj'
      rw [List.eq_of_mem_replicate hjr]
      simp [M.xv_vx (c - 29) j' (by omega)]
    have := M.defc (c - 29) (by omega)
    simp [lo, hi, h1, h2, e, this]
  · exact absurd (by rw [cl, if_neg h1, if_neg h2, if_neg h3]) hc

theorem Model.lex_vars {c i : ℕ} (hi : i < ln P c) (hi15 : i < 15) :
    c < 29 ∧ vu c i < 210 ∧ vv c i < 210 ∧ M.a (vu c i) = M.xv (vu c i) ∧
      M.a (vv c i) = M.xv (vv c i) := by
  have hb := M.b_le
  have key : c < 29 ∧ vu c i < 210 ∧ vv c i < 210 := by
    unfold ln at hi
    split at hi
    · rename_i h
      split at hi
      · unfold vu vv vx
        rw [if_pos h, if_pos h]
        omega
      · omega
    split at hi
    · rename_i h1 h2
      unfold vu vv vx
      rw [if_neg h1, if_neg h1]
      omega
    · omega
  exact ⟨key.1, key.2.1, key.2.2, M.a_x _ key.2.1, M.a_x _ key.2.2⟩

theorem Model.lex_le {c i : ℕ} (hi : i < ln P c) (he : M.chain c i = true)
    (hv : M.xv (vv c i) = true) : M.xv (vu c i) = true := by
  have hb := M.b_le
  rw [Model.chain, decide_eq_true_eq] at he
  unfold ln at hi
  split at hi
  · rename_i h
    split at hi
    swap
    · omega
    rename_i h'
    have e1 : ∀ m, M.xv (vu c m) = M.x m c := by
      intro m; rw [vu, if_pos h, M.xv_vx _ _ (by omega)]
    have e2 : ∀ m, M.xv (vv c m) = M.x m (c + 1) := by
      intro m; rw [vv, if_pos h, M.xv_vx _ _ (by omega)]
    rw [e1]
    rw [e2] at hv
    refine M.colLex c h'.1 h'.2 i hi (fun m hm => ?_) hv
    have := he m hm
    rwa [e1, e2] at this
  split at hi
  swap
  · omega
  rename_i h1 h2
  have e1 : ∀ m < 15, M.xv (vu c m) = M.x (c - 15) m := by
    intro m hm; rw [vu, if_neg h1, M.xv_vx _ _ hm]
  have e2 : ∀ m < 15, M.xv (vv c m) = M.x (c - 15 + 1) m := by
    intro m hm; rw [vv, if_neg h1, M.xv_vx _ _ hm]
  rw [e1 i (by omega)]
  rw [e2 i (by omega)] at hv
  refine M.rowLex (c - 15) (by omega) i hi (fun m hm => ?_) hv
  have := he m hm
  rwa [e1 m (by omega), e2 m (by omega)] at this

theorem Model.chain_succ {c i : ℕ} (he : M.chain c i = true)
    (h : M.xv (vu c i) = M.xv (vv c i)) : M.chain c (i + 1) = true := by
  rw [Model.chain, decide_eq_true_eq] at he ⊢
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h' | h'
  · exact he m h'
  · rw [h']; exact h

/-! ### Soundness of every clause -/

theorem sat_of_mem {a : ℕ → Bool} {l : List ℕ} {x : ℕ} (hx : x ∈ l) (h : litVal a x = true) :
    ∃ y ∈ l, litVal a y = true := ⟨x, hx, h⟩

theorem Model.gen_sound (hlen : ∀ c, (cl P c).length ≤ 24) (kind c i k : ℕ)
    (hne : genOf P kind c i k ≠ []) : ∃ y ∈ genOf P kind c i k, litVal M.a y = true := by
  have hb := M.b_le
  revert hne
  unfold genOf
  split
  · -- 0 : the count does not decrease
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hi1, hil, hk⟩ := h
    have hc := cl_lt_43 hil
    have h24 := hlen c
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litVal_pos, litVal_neg]
    rw [M.a_vs c (i - 1) k hc (by omega) hk, M.a_vs c i k hc (by omega) hk]
    have hs := M.count_succ hil
    simp only [Model.count, show i - 1 + 1 = i by omega, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    omega
  · -- 1
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hil, hk, hk0⟩ := h
    have hc := cl_lt_43 hil
    have h24 := hlen c
    have hs := M.count_succ hil
    have hl := M.a_x _ (M.lt_210 hil)
    by_cases hx : M.xv ((cl P c).getD i 0) = true
    swap
    · exact ⟨neg ((cl P c).getD i 0), List.mem_cons_self, by
        rw [litVal_neg, hl]; simpa using hx⟩
    rw [if_pos hx] at hs
    by_cases hk1 : k = 0
    · refine ⟨pos (vs c i k), by simp, ?_⟩
      rw [litVal_pos, M.a_vs c i k hc (by omega) hk]
      simp only [Model.count, decide_eq_true_eq]
      omega
    have hi1 : 1 ≤ i := by omega
    by_cases hprev : M.count c (i - 1) (k - 1) = true
    · refine ⟨pos (vs c i k), by simp, ?_⟩
      rw [litVal_pos, M.a_vs c i k hc (by omega) hk]
      simp only [Model.count, show i - 1 + 1 = i by omega, decide_eq_true_eq] at hprev ⊢
      omega
    · refine ⟨neg (vs c (i - 1) (k - 1)), by simp [hk1], ?_⟩
      rw [litVal_neg, M.a_vs c (i - 1) (k - 1) hc (by omega) (by omega)]
      simpa using hprev
  · -- 2
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hil, hk⟩ := h
    have hc := cl_lt_43 hil
    have h24 := hlen c
    have hs := M.count_succ hil
    have hl := M.a_x _ (M.lt_210 hil)
    by_cases hcur : M.count c i k = true
    swap
    · exact ⟨neg (vs c i k), List.mem_cons_self, by
        rw [litVal_neg, M.a_vs c i k hc (by omega) hk]; simpa using hcur⟩
    by_cases hx : M.xv ((cl P c).getD i 0) = true
    · exact ⟨pos ((cl P c).getD i 0), by simp, by rw [litVal_pos, hl]; exact hx⟩
    rw [if_neg hx] at hs
    simp only [Model.count, decide_eq_true_eq] at hcur
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      simp only [Nat.zero_add, List.take_zero, List.countP_nil] at hs hcur
      omega
    refine ⟨pos (vs c (i - 1) k), by simp [hi0], ?_⟩
    rw [litVal_pos, M.a_vs c (i - 1) k hc (by omega) hk]
    simp only [Model.count, show i - 1 + 1 = i by omega, decide_eq_true_eq]
    omega
  · -- 3
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hil, hk, hk1⟩ := h
    have hc := cl_lt_43 hil
    have h24 := hlen c
    have hs := M.count_succ hil
    by_cases hcur : M.count c i k = true
    swap
    · exact ⟨neg (vs c i k), List.mem_cons_self, by
        rw [litVal_neg, M.a_vs c i k hc (by omega) hk]; simpa using hcur⟩
    simp only [Model.count, decide_eq_true_eq] at hcur
    have hle : ((cl P c).take 1).countP M.xv ≤ 1 :=
      le_trans List.countP_le_length (by simp)
    have hle' : (if M.xv ((cl P c).getD i 0) then 1 else 0) ≤ 1 := by split <;> omega
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      simp only [Nat.zero_add] at hcur
      omega
    refine ⟨pos (vs c (i - 1) (k - 1)), by simp [hi0], ?_⟩
    rw [litVal_pos, M.a_vs c (i - 1) (k - 1) hc (by omega) (by omega)]
    simp only [Model.count, show i - 1 + 1 = i by omega, decide_eq_true_eq]
    omega
  · -- 4 : lower bound
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨h24, hnil, hlo, hlo8⟩ := h
    have hpos : 0 < (cl P c).length := List.length_pos_of_ne_nil hnil
    have hc := cl_lt_43 hpos
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_pos, M.a_vs c _ _ hc (by omega) (by omega)]
    have := (M.total c hnil).1
    simp only [Model.count, decide_eq_true_eq]
    rw [List.take_of_length_le (by omega)]
    omega
  · -- 5 : upper bound
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨h24, hnil, h8⟩ := h
    have hpos : 0 < (cl P c).length := List.length_pos_of_ne_nil hnil
    have hc := cl_lt_43 hpos
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_neg, M.a_vs c _ _ hc (by omega) h8]
    have := (M.total c hnil).2
    simp only [Model.count, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [List.take_of_length_le (by omega)]
    omega
  · -- 6
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hc, hi, hk, hb'⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litVal_pos, litVal_neg]
    rw [M.a_vy c i k hc hi (by omega), M.a_vx c k hc (by omega)]
    cases M.x c k <;> simp
  · -- 7
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hc, hi, hk, hb'⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litVal_pos, litVal_neg]
    rw [M.a_vy c i k hc hi (by omega), M.a_vx i k hi (by omega)]
    cases M.x i k <;> simp
  · -- 8 : pairs are covered
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hc, hi, hci, hb'⟩ := h
    obtain ⟨j, hj, h1, h2⟩ := M.cover c hc i hi hci
    refine ⟨pos (vy c i j), List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
    rw [litVal_pos, M.a_vy c i j hc hi (by omega), h1, h2]
    rfl
  · -- 9
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    have ht : c < 29 := by
      unfold ln at h
      split at h
      · omega
      split at h
      · omega
      · exact absurd rfl h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [litVal_pos, M.a_ve c 0 ht (by omega)]
    simp [Model.chain]
  · -- 10 : lexicographic order
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hi, hi15⟩ := h
    obtain ⟨ht, hu, hv, hau, hav⟩ := M.lex_vars hi hi15
    by_cases he : M.chain c i = true
    swap
    · exact ⟨neg (ve c i), List.mem_cons_self, by
        rw [litVal_neg, M.a_ve c i ht (by omega)]; simpa using he⟩
    by_cases hvv : M.xv (vv c i) = true
    swap
    · exact ⟨neg (vv c i), by simp, by rw [litVal_neg, hav]; simpa using hvv⟩
    refine ⟨pos (vu c i), by simp, ?_⟩
    rw [litVal_pos, hau]
    exact M.lex_le hi he hvv
  · -- 11
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hi, hi15⟩ := h
    obtain ⟨ht, hu, hv, hau, hav⟩ := M.lex_vars hi hi15
    by_cases he : M.chain c i = true
    swap
    · exact ⟨neg (ve c i), List.mem_cons_self, by
        rw [litVal_neg, M.a_ve c i ht (by omega)]; simpa using he⟩
    by_cases huu : M.xv (vu c i) = true
    swap
    · exact ⟨neg (vu c i), by simp, by rw [litVal_neg, hau]; simpa using huu⟩
    by_cases hvv : M.xv (vv c i) = true
    swap
    · exact ⟨neg (vv c i), by simp, by rw [litVal_neg, hav]; simpa using hvv⟩
    refine ⟨pos (ve c (i + 1)), by simp, ?_⟩
    rw [litVal_pos, M.a_ve c (i + 1) ht (by omega)]
    exact M.chain_succ he (by rw [huu, hvv])
  · -- 12
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hi, hi15⟩ := h
    obtain ⟨ht, hu, hv, hau, hav⟩ := M.lex_vars hi hi15
    by_cases he : M.chain c i = true
    swap
    · exact ⟨neg (ve c i), List.mem_cons_self, by
        rw [litVal_neg, M.a_ve c i ht (by omega)]; simpa using he⟩
    by_cases huu : M.xv (vu c i) = true
    · exact ⟨pos (vu c i), by simp, by rw [litVal_pos, hau]; exact huu⟩
    by_cases hvv : M.xv (vv c i) = true
    · exact ⟨pos (vv c i), by simp, by rw [litVal_pos, hav]; exact hvv⟩
    refine ⟨pos (ve c (i + 1)), by simp, ?_⟩
    rw [litVal_pos, M.a_ve c (i + 1) ht (by omega)]
    exact M.chain_succ he (by simp_all)
  · -- 13 : a trace marked as missed contains no point of the set
    split
    swap
    · exact fun h => absurd rfl h
    rename_i h
    intro _
    obtain ⟨hi, hb', hk⟩ := h
    set q := (unrank P.k 14 c).getD k 0 with hq
    have hqm : q ∈ unrank P.k 14 c := by
      rw [hq, List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    have hq14 := unrank_lt 14 P.k c q hqm
    by_cases hz : M.a (vz c i) = true
    swap
    · exact ⟨neg (vz c i), List.mem_cons_self, by rw [litVal_neg]; simpa using hz⟩
    refine ⟨neg (vx q i), by simp, ?_⟩
    rw [litVal_neg, M.a_vx q i hq14 (by omega)]
    rw [M.a_vz c i (by omega), List.all_eq_true] at hz
    exact hz q hqm
  · -- 14 : some trace is missed
    split_ifs with hb'
    intro _
    obtain ⟨j, hj, hm⟩ := M.nohit (unrank P.k 14 c) (unrank_length _ _ _) (unrank_lt _ _ _)
    refine ⟨pos (vz c j), List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
    rw [litVal_pos, M.a_vz c j (by omega), List.all_eq_true]
    intro p hp
    simp [hm p hp]
  · exact fun h => absurd rfl h

/-- Every clause that is generated from a tag is satisfied. -/
theorem Model.good (hlen : ∀ c, (cl P c).length ≤ 24) (tg : ℕ) :
    gen P tg = [] ∨ ∃ y ∈ gen P tg, litVal M.a y = true := by
  by_cases h : gen P tg = []
  · exact Or.inl h
  · exact Or.inr (M.gen_sound hlen _ _ _ _ h)

end TH

/-
A small reverse-unit-propagation (LRAT-style) checker that runs in the kernel.
A clause is a natural number whose bits are its literals: bit `2*v` is the variable `v`,
bit `2*v+1` is its negation.
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Set
import Mathlib.Tactic.Linarith

namespace TH

/-- Value of the literal with index `i` under the assignment `a`. -/
def litVal (a : ℕ → Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then a (i / 2) else !a (i / 2)

/-- The clause `C` has a true literal. -/
def Sat (a : ℕ → Bool) (C : ℕ) : Prop := ∃ i, C.testBit i = true ∧ litVal a i = true

/-- Force the evaluation of a number before passing it on (for the kernel). -/
def force {α : Sort*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq {α : Sort*} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

/-! ### A binary trie holding the clauses -/

inductive Tr where
  | leaf : Tr
  | node (v : ℕ) (l r : Tr) : Tr

def Tr.val : Tr → ℕ
  | .leaf => 0
  | .node v _ _ => v

def Tr.left : Tr → Tr
  | .leaf => .leaf
  | .node _ l _ => l

def Tr.right : Tr → Tr
  | .leaf => .leaf
  | .node _ _ r => r

def Tr.get : ℕ → Tr → ℕ → ℕ
  | 0, t, _ => t.val
  | d + 1, t, i => cond (i % 2 == 0) (Tr.get d t.left (i / 2)) (Tr.get d t.right (i / 2))

def Tr.force {α : Sort*} (t : Tr) (k : Tr → α) : α :=
  match t with
  | .leaf => k .leaf
  | .node v l r => k (.node v l r)

theorem Tr.force_eq {α : Sort*} (t : Tr) (k : Tr → α) : t.force k = k t := by
  cases t <;> rfl

/-- Insertion, written so that the kernel does not build up chains of projections. -/
def Tr.set : ℕ → Tr → ℕ → ℕ → Tr
  | 0, t, _, v =>
    match t with
    | .leaf => .node v .leaf .leaf
    | .node _ l r => .node v l r
  | d + 1, t, i, v =>
    match t with
    | .leaf =>
      cond (i % 2 == 0)
        ((Tr.set d .leaf (i / 2) v).force fun l => .node 0 l .leaf)
        ((Tr.set d .leaf (i / 2) v).force fun r => .node 0 .leaf r)
    | .node w l r =>
      cond (i % 2 == 0)
        ((Tr.set d l (i / 2) v).force fun l' => .node w l' r)
        ((Tr.set d r (i / 2) v).force fun r' => .node w l r')

def Tr.All (P : ℕ → Prop) : Tr → Prop
  | .leaf => True
  | .node v l r => P v ∧ l.All P ∧ r.All P

theorem Tr.All.val {P : ℕ → Prop} (h0 : P 0) {t : Tr} (h : t.All P) : P t.val := by
  cases t with
  | leaf => exact h0
  | node v l r => exact h.1

theorem Tr.All.left {P : ℕ → Prop} {t : Tr} (h : t.All P) : t.left.All P := by
  cases t with
  | leaf => trivial
  | node v l r => exact h.2.1

theorem Tr.All.right {P : ℕ → Prop} {t : Tr} (h : t.All P) : t.right.All P := by
  cases t with
  | leaf => trivial
  | node v l r => exact h.2.2

theorem Tr.All.get {P : ℕ → Prop} (h0 : P 0) :
    ∀ (d : ℕ) (t : Tr) (i : ℕ), t.All P → P (Tr.get d t i)
  | 0, t, _, h => h.val h0
  | d + 1, t, i, h => by
    rw [Tr.get]
    cases i % 2 == 0
    · exact Tr.All.get h0 d _ _ h.right
    · exact Tr.All.get h0 d _ _ h.left

theorem Tr.All.set {P : ℕ → Prop} (h0 : P 0) :
    ∀ (d : ℕ) (t : Tr) (i v : ℕ), t.All P → P v → (Tr.set d t i v).All P
  | 0, .leaf, _, _, _, hv => ⟨hv, trivial, trivial⟩
  | 0, .node _ _ _, _, _, h, hv => ⟨hv, h.2.1, h.2.2⟩
  | d + 1, .leaf, i, v, _, hv => by
    rw [Tr.set]
    cases i % 2 == 0
    · simp only [Bool.cond_false, Tr.force_eq]
      exact ⟨h0, trivial, Tr.All.set h0 d _ _ _ trivial hv⟩
    · simp only [Bool.cond_true, Tr.force_eq]
      exact ⟨h0, Tr.All.set h0 d _ _ _ trivial hv, trivial⟩
  | d + 1, .node w l r, i, v, h, hv => by
    rw [Tr.set]
    cases i % 2 == 0
    · simp only [Bool.cond_false, Tr.force_eq]
      exact ⟨h.1, h.2.1, Tr.All.set h0 d _ _ _ h.2.2 hv⟩
    · simp only [Bool.cond_true, Tr.force_eq]
      exact ⟨h.1, Tr.All.set h0 d _ _ _ h.2.1 hv, h.2.2⟩

/-! ### The checker -/

/-- The bit of the negation of the literal whose bit is `R = 2 ^ k`. -/
def flip (R : ℕ) : ℕ := cond (R % 3 == 1) (R <<< 1) (R >>> 1)

/-- Unit propagation along the hints.  `F` is the set of falsified literals. -/
def loop (d : ℕ) (db : Tr) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, F, hs =>
    force (Tr.get d db (hs &&& 131071)) fun C =>
      cond (C == 0) false <|
        force (C ^^^ (C &&& F)) fun R =>
          cond (R == 0) true <|
            cond (R &&& (R - 1) == 0)
              (force (F ||| flip R) fun F' => force (hs >>> 17) fun hs' => loop d db n F' hs')
              false

/-- Unpack `n` literals into a clause. -/
def maskOf : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, s, acc => force (acc ||| (1 <<< (s &&& 131071))) fun acc' => force (s >>> 17) fun s' => maskOf n s' acc'

/-- A step packs: the number of literals, the number of hints, the literals, the hints.
The result is `true` if the empty clause is derived; otherwise the clause database reached at
the end is handed to `k`. -/
def runK (d : ℕ) (k : Tr → Bool) : List ℕ → ℕ → Tr → Bool
  | [], _, db => k db
  | s :: rest, id, db =>
    force (s &&& 131071) fun nl =>
    force ((s >>> 17) &&& 131071) fun nh =>
    force (s >>> 34) fun ls =>
    force (maskOf nl ls 0) fun D =>
    force (s >>> (34 + 17 * nl)) fun hs =>
      cond (loop d db nh D hs)
        (cond (D == 0) true <| force (id + 1) fun id' =>
          (Tr.set d db id D).force fun db' => runK d k rest id' db')
        false

/-! ### Soundness -/

theorem flip_two_pow (k : ℕ) :
    flip (2 ^ k) = 2 ^ (if k % 2 = 0 then k + 1 else k - 1) := by
  have h3 : ∀ m, 2 ^ (2 * m) % 3 = 1 := by
    intro m
    rw [pow_mul, Nat.pow_mod]
    simp
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = 2 * m := by omega
    have h0 : k % 2 = 0 := by omega
    have h1 : 2 ^ k % 3 = 1 := by rw [hk]; exact h3 m
    simp [flip, h0, h1, Nat.shiftLeft_eq, pow_succ]
  · have h0 : k % 2 = 1 := by omega
    have h1 : 2 ^ k % 3 = 2 := by
      rw [hm, pow_succ, Nat.mul_mod, h3 m]
    have h2 : 2 ^ k / 2 = 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    simp [flip, h0, h1, Nat.shiftRight_eq_div_pow, h2]

theorem litVal_flip (a : ℕ → Bool) (k : ℕ) :
    litVal a (if k % 2 = 0 then k + 1 else k - 1) = !litVal a k := by
  unfold litVal
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : (k + 1) % 2 = 1 := by omega
    have h2 : (k + 1) / 2 = k / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (k - 1) % 2 = 0 := by omega
    have h2 : (k - 1) / 2 = k / 2 := by omega
    simp [h, h1, h2]

/-- All literals of `F` are false. -/
def Falsified (a : ℕ → Bool) (F : ℕ) : Prop := ∀ i, F.testBit i = true → litVal a i = false

def Good (a : ℕ → Bool) (C : ℕ) : Prop := C = 0 ∨ Sat a C

theorem loop_false (a : ℕ → Bool) (d : ℕ) (db : Tr) (hdb : db.All (Good a)) :
    ∀ (n F hs : ℕ), Falsified a F → loop d db n F hs = true → False := by
  intro n
  induction n with
  | zero => intro F hs _ h; simp [loop] at h
  | succ n ih =>
    intro F hs hF h
    rw [loop] at h
    simp only [force_eq] at h
    set C := Tr.get d db (hs &&& 131071) with hC
    have hg : Good a C := Tr.All.get (Or.inl rfl) _ _ _ hdb
    by_cases hC0 : C = 0
    · simp [hC0] at h
    obtain ⟨i, hi, hv⟩ := hg.resolve_left hC0
    have hiF : F.testBit i = false := by
      by_contra hh
      rw [hF i (by simpa using hh)] at hv
      exact Bool.false_ne_true hv
    set R := C ^^^ (C &&& F) with hR
    have hRi : R.testBit i = true := by
      simp [hR, Nat.testBit_xor, Nat.testBit_and, hi, hiF]
    have hR0 : R ≠ 0 := by
      intro h0
      rw [h0] at hRi
      simp at hRi
    have hCb : (C == 0) = false := by simpa using hC0
    have hRb : (R == 0) = false := by simpa using hR0
    rw [hCb, cond_false, hRb, cond_false] at h
    by_cases hp : (R &&& (R - 1) == 0) = true
    swap
    · rw [Bool.not_eq_true] at hp
      rw [hp, cond_false] at h
      exact Bool.false_ne_true h
    rw [hp, cond_true] at h
    have hp' : R &&& (R - 1) = 0 := by simpa using hp
    obtain ⟨k, hk⟩ : ∃ k, R = 2 ^ k :=
      (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hR0).mp hp'
    have hik : i = k := by
      rw [hk, Nat.testBit_two_pow] at hRi
      exact (of_decide_eq_true hRi).symm
    refine ih _ _ ?_ h
    intro j hj
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    rcases hj with hj | hj
    · exact hF j hj
    · rw [hk, flip_two_pow, Nat.testBit_two_pow] at hj
      rw [← of_decide_eq_true hj, litVal_flip, ← hik, hv]
      rfl

theorem runK_false (a : ℕ → Bool) (d : ℕ) (k : Tr → Bool)
    (hk : ∀ db, db.All (Good a) → k db = true → False) :
    ∀ (steps : List ℕ) (id : ℕ) (db : Tr), db.All (Good a) → runK d k steps id db = true → False := by
  intro steps
  induction steps with
  | nil => intro id db hdb h; exact hk db hdb (by simpa [runK] using h)
  | cons s rest ih =>
    intro id db hdb h
    rw [runK] at h
    simp only [force_eq, Tr.force_eq] at h
    set D := maskOf (s &&& 131071) (s >>> 34) 0 with hD
    by_cases hl : loop d db (s >>> 17 &&& 131071) D (s >>> (34 + 17 * (s &&& 131071))) = true
    swap
    · rw [Bool.not_eq_true] at hl
      rw [hl, cond_false] at h
      exact Bool.false_ne_true h
    rw [hl, cond_true] at h
    have hsat : Sat a D := by
      by_contra hns
      refine loop_false a d db hdb _ D _ ?_ hl
      intro i hi
      by_contra hv
      exact hns ⟨i, hi, by simpa using hv⟩
    have hD0 : D ≠ 0 := by
      obtain ⟨i, hi, -⟩ := hsat
      intro h0
      rw [h0] at hi
      simp at hi
    have hDb : (D == 0) = false := by simpa using hD0
    rw [hDb, cond_false] at h
    exact ih _ _ (Tr.All.set (Or.inl rfl) _ _ _ _ hdb (Or.inr hsat)) h

end TH

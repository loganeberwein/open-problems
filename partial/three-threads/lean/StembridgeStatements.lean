/-
Stembridge monomial characters: definitions and target statements.
Core Lean 4 only (no Mathlib), so the definitions can be run with `#eval`.
Rows are 0,…,n-1. The letter `r` stands for x_{r+1,r+2} = 1 + s_{r+1} and acts on rows r, r+1.
-/
namespace Stembridge

/-- Effect of a crossing on rows `r, r+1`. -/
def swapRow (r p : Nat) : Nat := if p = r then r + 1 else if p = r + 1 then r else p

/-- Row reached from `p` after one pass through the word; `t` says which letters cross. -/
def pass : List Nat → List Bool → Nat → Nat
  | r :: w, c :: t, p => pass w t (if c then swapRow r p else p)
  | _, _, p => p

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, p => p
  | m + 1, p => iter f m (f p)

/-- All tangles on a word of length `L`. -/
def tangles : Nat → List (List Bool)
  | 0 => [[]]
  | L + 1 => (tangles L).flatMap fun t => [false :: t, true :: t]

/-- All lists of length `K` with entries `< n`. -/
def starts (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | K + 1 => (starts n K).flatMap fun x => (List.range n).map fun a => a :: x

/-- The rows covered by the arcs: `x_i, w x_i, …, w^(l_i - 1) x_i`. -/
def covered (f : Nat → Nat) (lam x : List Nat) : List Nat :=
  (lam.zip x).flatMap fun (l, a) => (List.range l).map fun m => iter f m a

/-- End points `w^(l_i) x_i` of the arcs. -/
def ends (f : Nat → Nat) (lam x : List Nat) : List Nat :=
  (lam.zip x).map fun (l, a) => iter f l a

/-- `(t, x)` is a configuration: the arcs use every row once and the ends permute the starts. -/
def isConfig (n : Nat) (lam x : List Nat) (f : Nat → Nat) : Bool :=
  (List.range n).all (fun p => (covered f lam x).count p == 1) &&
  (ends f lam x).all fun e => x.contains e

/-- Parity (true = odd) of the permutation `σ` with `end_i = x_{σ i}`. -/
def oddSigma (lam x : List Nat) (f : Nat → Nat) : Bool :=
  let s := (ends f lam x).map fun e => x.idxOf e
  let K := s.length
  ((List.range K).flatMap fun i => (List.range K).filter fun j =>
    decide (i < j) && decide (s.getD j 0 < s.getD i 0)).length % 2 == 1

/-- Number of configurations of the given parity. -/
def count (odd : Bool) (n : Nat) (lam word : List Nat) : Nat :=
  ((tangles word.length).map fun t =>
    ((starts n lam.length).filter fun x =>
      isConfig n lam x (pass word t) && (oddSigma lam x (pass word t) == odd)).length).sum

/-- `(∏ mᵢ!) · φ^λ(π) = #even − #odd`; positivity of `φ^λ` on the word. -/
def Positive (lam : List Nat) : Prop :=
  ∀ word : List Nat, (∀ r ∈ word, r + 1 < lam.sum) →
    count true lam.sum lam word ≤ count false lam.sum lam word

/-- TARGET 1a (proved in the note, Theorem 1.9): shapes `(kb, b, …, b)`. -/
def StretchedHook : Prop := ∀ k b m : Nat, 0 < k → 0 < b → Positive ((k * b) :: List.replicate m b)

/-- TARGET 1b (proved in the note, Theorem 1.9; earlier by Ganesh–Nguyen): all two-row shapes. -/
def TwoRow : Prop := ∀ a b : Nat, 0 < a → 0 < b → Positive [a, b]

/-- OPEN: three-row shapes. -/
def ThreeRow : Prop := ∀ a b c : Nat, 0 < a → 0 < b → 0 < c → Positive [a, b, c]

-- Sanity checks against the C++ programs in the repository.
#eval (count false 5 [2,2,1] [1,0,2,3], count true 5 [2,2,1] [1,0,2,3])  -- (34, 32)

end Stembridge

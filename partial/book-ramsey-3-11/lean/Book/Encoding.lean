/-
CNF for "a red-B3-free, blue-B11-free colouring of K₂₈ with maximum red degree D".

Vertex 0 has red degree D and red neighbourhood {1..D}. Variable `28*u+v` (u < v) says
that uv is red. Every further variable is a *gate*: an OR of ANDs of earlier literals.
-/
import Std.Sat.CNF

open Std.Sat

namespace Book

abbrev Lit := Nat × Bool
abbrev Gate := List (List Lit)

def base : Nat := 784

def evar (u v : Nat) : Nat := if u < v then u * 28 + v else v * 28 + u

/-- Gates (numbered consecutively) together with the clauses that constrain them. -/
structure Block where
  gates : List Gate
  asserts : List (List Lit)

/-- Place blocks one after another; each is told the number of its first variable. -/
def run (start : Nat) : List (Nat → Block) → Block
  | [] => ⟨[], []⟩
  | f :: fs =>
    let b := f start
    let r := run (start + b.gates.length) fs
    ⟨b.gates ++ r.gates, b.asserts ++ r.asserts⟩

/-! ### Sequential counter -/

/-- One counter layer: `t[k] = s[k] ∨ (l ∧ s[k-1])`. -/
def layer (s : List Nat) (l : Lit) (cap : Nat) : List Gate :=
  (List.range (min (s.length + 1) (cap + 1))).map fun k =>
    (match s[k]? with | some v => [[(v, true)]] | none => []) ++
    (if k = 0 then [[l]] else match s[k-1]? with | some w => [[l, (w, true)]] | none => [])

def counter (cap : Nat) : Nat → List Lit → List Nat → List Gate × List Nat
  | _, [], s => ([], s)
  | start, l :: ls, s =>
    let g := layer s l cap
    let r := counter cap (start + g.length) ls (List.range' start g.length)
    (g ++ r.1, r.2)

/-- "If the literals of `guard` are all false, at most `cap` of `lits` are true." -/
def atMost (start cap : Nat) (lits guard : List Lit) : Block :=
  let r := counter cap start lits []
  ⟨r.1, match r.2[cap]? with | some v => [guard ++ [(v, false)]] | none => []⟩

/-! ### The constraints -/

def others (u v : Nat) : List Nat := (List.range 28).filter fun w => w != u && w != v

/-- Vertex 0 is red exactly to `1..D`. -/
def rootBlock (D : Nat) (_ : Nat) : Block :=
  ⟨[], (others 0 0).map fun v => [(evar 0 v, decide (v ≤ D))]⟩

/-- Vertex `v` has red degree at most `D`. -/
def degBlock (D v start : Nat) : Block :=
  atMost start D ((others v v).map fun w => (evar v w, true)) []

/-- The pair `uv`, if it has colour `c`, has at most `cap` pages of colour `c`. -/
def pageBlock (c : Bool) (cap u v start : Nat) : Block :=
  let pages : List Gate := (others u v).map fun w => [[(evar u w, c), (evar v w, c)]]
  let b := atMost (start + pages.length) cap
    ((List.range' start pages.length).map fun p => (p, true)) [(evar u v, !c)]
  ⟨pages ++ b.gates, b.asserts⟩

/-! ### Symmetry breaking -/

def swap (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

def allPairs : List (Nat × Nat) :=
  (List.range 28).flatMap fun u => ((List.range 28).filter fun v => u < v).map fun v => (u, v)

/-- Pairs away from vertex 0 whose variable is moved by the transposition `(i j)`. -/
def movedPairs (i j : Nat) : List (Nat × Nat) :=
  allPairs.filter fun p => p.1 != 0 && evar (swap i j p.1) (swap i j p.2) != evar p.1 p.2

def lexChain : Nat → Nat → List (Nat × Nat) → Block
  | _, _, [] => ⟨[], []⟩
  | start, prev, (x, y) :: r =>
    let rest := lexChain (start + 1) start r
    ⟨[[(prev, true), (x, true), (y, true)], [(prev, true), (x, false), (y, false)]] :: rest.gates,
     [(prev, false), (x, true), (y, false)] :: rest.asserts⟩

def lexBlock (i j start : Nat) : Block :=
  let b := lexChain (start + 1) start
    ((movedPairs i j).map fun p => (evar p.1 p.2, evar (swap i j p.1) (swap i j p.2)))
  ⟨[[]] :: b.gates, b.asserts⟩

/-- Transpositions at distance 1 and 2 inside `{1..D}` and inside `{D+1..27}`. -/
def swaps (D : Nat) : List (Nat × Nat) :=
  [1, 2].flatMap fun d =>
    ((List.range 28).filter fun i => 1 ≤ i && (i + d ≤ D || (D < i && i + d < 28))).map
      fun i => (i, i + d)

def blocks (D : Nat) : List (Nat → Block) :=
  rootBlock D ::
  (others 0 0).map (degBlock D) ++
  allPairs.flatMap (fun p => [pageBlock true 2 p.1 p.2, pageBlock false 10 p.1 p.2]) ++
  (swaps D).map fun p => lexBlock p.1 p.2

/-! ### CNF -/

def gateClauses : Nat → List Gate → List (List Lit)
  | _, [] => []
  | v, g :: gs => g.map (fun P => P.map (fun l => (l.1, !l.2)) ++ [(v, true)]) ++ gateClauses (v + 1) gs

def cnfOf (b : Block) : CNF Nat :=
  ⟨((gateClauses base b.gates ++ b.asserts).map CNF.Clause.ofLiterals).toArray⟩

def formula (D : Nat) : CNF Nat := cnfOf (run base (blocks D))

/-- Every gate only reads earlier variables. -/
def wfGates : Nat → List Gate → Bool
  | _, [] => true
  | v, g :: gs => (g.all fun P => P.all fun l => decide (l.1 < v)) && wfGates (v + 1) gs

end Book

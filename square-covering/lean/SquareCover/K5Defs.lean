/-
  The finite checks for the k = 5 certificate (computable definitions only).

  Lattice units: a point `⟨x, y, w⟩` is `(x/6, y/6)` with weight `w/1000`.
  `t = tan (θ/2)`.  For a lattice difference `(i, j)` the quadratic
  `q_{i,j}(t) = (6+i) t² - 2 j t + (6-i)` is positive iff `i cos θ + j sin θ < 6`.
-/
namespace SquareCover.K5

structure Pt where
  x : Nat
  y : Nat
  w : Nat
  deriving DecidableEq

/-- A point together with its coordinates along the sides of a tilted square. -/
structure UV where
  u : Nat
  v : Nat
  pt : Pt

/-- Coordinates for `tan (θ/2) = p/q`, scaled by `q² + p²`; `v` is shifted by `30·S`. -/
def toUV (p q : Nat) (a : Pt) : UV :=
  ⟨a.x * (q * q - p * p) + a.y * (2 * p * q),
   a.y * (q * q - p * p) + 30 * (2 * p * q) - a.x * (2 * p * q), a⟩

def ins (a : UV) : List UV → List UV
  | [] => [a]
  | b :: l => if Nat.ble a.v b.v then a :: b :: l else b :: ins a l

/-- Insertion sort by `v` (only a fallback, never reached on the data). -/
def fsort (l : List UV) : List UV := l.foldr ins []

def merge : Nat → List UV → List UV → List UV
  | 0, l, r => fsort (l ++ r)
  | _ + 1, [], r => r
  | _ + 1, a :: l, [] => a :: l
  | f + 1, a :: l, b :: r =>
      if Nat.ble a.v b.v then a :: merge f l (b :: r) else b :: merge f (a :: l) r

def mergePairs : List (List UV) → List (List UV)
  | x :: y :: r => merge (x.length + y.length) x y :: mergePairs r
  | l => l

def msort : Nat → List (List UV) → List UV
  | _, [] => []
  | _, [x] => x
  | 0, ls => fsort ls.flatten
  | f + 1, ls => msort f (mergePairs ls)

/-- Merge sort by `v`, structurally recursive so that the kernel can run it. -/
def isort (l : List UV) : List UV := msort 20 (l.map fun a => [a])

/-- Sliding window of height `N` over a list sorted by `v`: `l` starts at the window's lower
element, `ar` is what has not yet entered, `sm` is the weight in between. -/
def go (N W : Nat) : Nat → List UV → List UV → Nat → Bool
  | 0, _, _, _ => false
  | _ + 1, [], _, _ => true
  | f + 1, h :: l, [], sm => Nat.ble sm W && go N W f l [] (sm - h.pt.w)
  | f + 1, h :: l, a :: ar, sm =>
      if Nat.ble (h.v + N) a.v then Nat.ble sm W && go N W f l (a :: ar) (sm - h.pt.w)
      else go N W f (h :: l) ar (sm + a.pt.w)

/-- All windows whose lower `u`-edge is at `a`. -/
def checkAt (N : Nat) (L : List UV) (a : UV) : Bool :=
  let st := L.filter fun b => Nat.ble a.u b.u && Nat.blt b.u (a.u + N)
  go N 1000 (2 * st.length + 1) st st 0

/-- Every open unit square with `tan (θ/2) = p/q` has weight at most 1000: check all windows. -/
def checkSample (pts : List Pt) (p q : Nat) : Bool :=
  let N := 6 * (q * q + p * p)
  let L := isort (pts.map (toUV p q))
  L.all (checkAt N L)

/-- A slice of `checkSample`, to keep each kernel check small. -/
def checkChunk (pts : List Pt) (p q k m : Nat) : Bool :=
  let N := 6 * (q * q + p * p)
  let L := isort (pts.map (toUV p q))
  ((L.drop k).take m).all (checkAt N L)

theorem all_of_chunks (l : List UV) (f : UV → Bool) (m : Nat) :
    ∀ n, l.length ≤ n * m → (∀ j, j < n → ((l.drop (j * m)).take m).all f = true) →
      l.all f = true := by
  intro n
  induction n generalizing l with
  | zero =>
      intro h _
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this]
  | succ n IH =>
      intro h hc
      have h0 := hc 0 (Nat.succ_pos _)
      rw [Nat.zero_mul, List.drop_zero] at h0
      have h1 : (l.drop m).all f = true := by
        refine IH (l.drop m) ?_ fun j hj => ?_
        · rw [List.length_drop, Nat.succ_mul] at *; omega
        · rw [List.drop_drop]
          have := hc (j + 1) (Nat.succ_lt_succ hj)
          rwa [Nat.succ_mul, Nat.add_comm] at this
      rw [← List.take_append_drop m l, List.all_append, h0, h1]
      rfl

theorem checkSample_of_chunks (pts : List Pt) (p q m n : Nat)
    (hlen : (isort (pts.map (toUV p q))).length ≤ n * m)
    (h : ∀ j, j < n → checkChunk pts p q (j * m) m = true) : checkSample pts p q = true :=
  all_of_chunks _ _ m n hlen h

/-- A cell `[a, b]/10^12` of angles with two sample angles and a pivot difference. -/
structure Cell where
  a : Int
  b : Int
  s1 : Nat × Nat
  s2 : Nat × Nat
  piv : Int × Int
  /-- A rational root `root.1 / root.2` inside the cell (`root.2 = 0`: none). -/
  root : Nat × Nat

def D : Int := 1000000000000

/-- `d² · q_{i,j}(n/d)`. -/
def qv (i j n d : Int) : Int := (6 + i) * n * n - 2 * j * n * d + (6 - i) * d * d

/-- The lattice differences that can occur inside a unit square: `i² + j² < 72`. -/
def diffs : List (Int × Int) :=
  let r : List Int := (List.range 17).map fun (n : Nat) => Int.ofNat n - 8
  (r.flatMap fun i => r.map fun j => (i, j)).filter fun d => decide (d.1 * d.1 + d.2 * d.2 < 72)

/-- `q_{i,j} ≤ 0` on `[a, b]/D`, by its three Bernstein coefficients. -/
def nonpos (i j a b : Int) : Bool :=
  decide (qv i j a D ≤ 0) && decide (qv i j b D ≤ 0) &&
  decide (qv i j a D + ((6 + i) * a - j * D) * (b - a) ≤ 0)

/-- `q_{i,j}` and `q_{k,l}` are proportional. -/
def prop (i j k l : Int) : Bool :=
  decide ((6 + i) * (-l) = (6 + k) * (-j)) && decide ((6 + i) * (6 - k) = (6 + k) * (6 - i)) &&
  decide ((-j) * (6 - k) = (-l) * (6 - i))

def pos (i j : Int) (s : Nat × Nat) : Bool := decide (0 < qv i j s.1 s.2)

/-- `q_{i,j}` is nowhere positive on the cell, or positive at both samples. -/
def easy (c : Cell) (d : Int × Int) : Bool :=
  nonpos d.1 d.2 c.a c.b || (pos d.1 d.2 c.s1 && pos d.1 d.2 c.s2)

/-- Irrational critical value: the other quadratics changing sign are multiples of the pivot. -/
def pivotOK (c : Cell) : Bool :=
  decide (qv c.piv.1 c.piv.2 c.s1.1 c.s1.2 < 0) && pos c.piv.1 c.piv.2 c.s2 &&
  diffs.all fun d => easy c d || prop d.1 d.2 c.piv.1 c.piv.2

/-- Rational critical value `r`: the other quadratics changing sign vanish at `r` and are
monotone on the cell; `s1` serves `t ≤ r` and `s2` serves `t > r`. -/
def rootOK (c : Cell) : Bool :=
  decide (0 < c.root.2) && decide (c.a * c.root.2 ≤ c.root.1 * D) &&
  decide (c.root.1 * D ≤ c.b * c.root.2) &&
  diffs.all fun d => easy c d ||
    (decide (qv d.1 d.2 c.root.1 c.root.2 = 0) &&
      ((decide (0 < (6 + d.1) * c.a - d.2 * D) && decide (0 < (6 + d.1) * c.b - d.2 * D) &&
          pos d.1 d.2 c.s2) ||
       (decide ((6 + d.1) * c.a - d.2 * D < 0) && decide ((6 + d.1) * c.b - d.2 * D < 0) &&
          pos d.1 d.2 c.s1)))

def cellOK (c : Cell) : Bool :=
  decide (c.a < c.b) && decide (0 < c.s1.2) && decide (0 < c.s2.2) &&
  (diffs.all (easy c) || pivotOK c || rootOK c)

/-- The cells are consecutive, starting at `x`, and reach at least `top`. -/
def chain (top : Int) : Int → List Cell → Bool
  | x, [] => decide (top ≤ x)
  | x, c :: l => decide (c.a = x) && chain top c.b l

end SquareCover.K5

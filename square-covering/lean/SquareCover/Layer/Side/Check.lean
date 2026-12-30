/-
  Computable vertex check for the side inequality, generic over the number type.
  (Mathlib-free; soundness is proved separately.)

  `G(t, y0)` = line mass in the square minus the area of the square below height `3/2`, where
  `y0` is the height of the lowest vertex and `t` the offset of a vertical line from it.  The check
  evaluates an upper bound of `G` at every vertex of the arrangement of its break lines.
  Line densities are multiplied by `10000`, and `G` with them.
-/
import Init

namespace SquareCover.Layer.Side

/-- A number type: exact field operations and a partial sign test. -/
structure Ops (α : Type) where
  ofFrac : Int → Nat → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  /-- `some true` only if the value is `≤ 0`, `some false` only if it is `> 0`; else `none`. -/
  le0 : α → Option Bool

variable {α : Type} (o : Ops α)

def leq (a b : α) : Option Bool := o.le0 (o.sub a b)
def lth (a b : α) : Option Bool := (o.le0 (o.sub b a)).map (!·)
def mn (a b : α) : Option α := (leq o a b).map (cond · a b)
def nat (n : Nat) : α := o.ofFrac n 1
def neg (a : α) : α := o.sub (nat o 0) a

/-- Line densities (times `10000`) on the height intervals `[i/4, (i+1)/4]`. -/
def lamW : List Int := [6756, 6438, 3662, 5000, 6816]
/-- Horizontal lines: (height in quarters, density times `10000`). -/
def layW : List (Nat × Int) := [(0, 4188), (3, 348), (4, 2068), (5, 1228)]

/-- `10000 ∫₀^z λ`. -/
def Lam (z : α) : Option α := do
  let rec go : List Int → Nat → α → Option α
    | [], _, acc => some acc
    | w :: l, i, acc => do
      if (← leq o z (o.ofFrac i 4)) then some acc
      else if (← leq o z (o.ofFrac (i + 1) 4)) then
        some (o.add acc (o.mul (o.ofFrac w 1) (o.sub z (o.ofFrac i 4))))
      else go l (i + 1) (o.add acc (o.ofFrac w 4))
  go lamW 0 (nat o 0)

/-- Data of one angle: `c ≥ s > 0`, squares of side `a` for the lines and `σ` for the area. -/
structure Ang (α : Type) where
  c : α
  s : α
  a : α
  sig : α
  ntan : Nat

/-- Derived quantities. -/
structure Geo (α : Type) where
  as_ : α
  ac : α
  T : α
  off : α
  sc : α
  ss : α
  scn : α
  Ts : α
  slL : α
  slR : α
  tp : α
  tang : List α
  tb : List α

def geo (g : Ang α) : Option (Geo α) := do
  let as_ := o.mul g.s g.a
  let ac := o.mul g.c g.a
  let T := o.add as_ ac
  let off := o.mul (o.mul (o.sub g.a g.sig) (o.add g.c g.s)) (o.ofFrac 1 2)
  let ss := o.mul g.s g.sig
  let scn := o.mul g.c g.sig
  let z0 := o.sub (o.ofFrac 1 4) off
  let tang := if (← leq o ss z0) then [] else
    (List.range (g.ntan + 1)).map fun (i : Nat) => o.add z0 (o.mul (o.sub ss z0) (o.ofFrac i g.ntan))
  let tb := List.zipWith (fun a b => o.mul (o.add a b) (o.ofFrac 1 2)) tang tang.tail
  some { as_, ac, T, off, sc := o.mul g.s g.c, ss, scn, Ts := o.add ss scn,
         slL := neg o (o.div g.c g.s), slR := o.div g.s g.c, tp := o.sub ac as_, tang, tb }

variable (g : Ang α) (q : Geo α)

/-- Lower end of the chord at offset `t`, relative to the lowest vertex. -/
def lo (t : α) : Option α := do
  if (← leq o t (nat o 0)) then some (o.mul q.slL t) else some (o.mul q.slR t)

def hi (t : α) : Option α := do
  if (← leq o t q.tp) then some (o.add q.T (o.mul (o.sub t q.tp) q.slR))
  else some (o.add q.T (o.mul (o.sub t q.tp) q.slL))

/-- Length of the chord on the horizontal line at height `z` above the lowest vertex. -/
def wid (z : α) : Option (Option α) := do
  if (← leq o z (nat o 0)) then some none
  else if (← leq o q.T z) then some none
  else
    let m ← mn o (o.div z q.sc) (o.div g.a g.c)
    let m ← mn o m (o.div (o.sub q.T z) q.sc)
    some (some m)

def minList : α → List α → Option α
  | b, [] => some b
  | b, v :: l => do minList (← mn o b v) l

/-- Upper bound of `-(area of the inner square below 3/2)`, times `10000`. -/
def aneg (y0 : α) : Option α := do
  let z := o.sub (o.sub (o.ofFrac 3 2) q.off) y0
  let W := nat o 10000
  let sig2 := o.mul g.sig g.sig
  let two := o.mul (nat o 2) q.sc
  if (← leq o z (nat o 0)) then some (nat o 0)
  else if (← leq o q.Ts z) then some (neg o (o.mul W sig2))
  else if (← leq o z q.ss) then
    let v (zk : α) := o.sub (o.div (o.mul zk zk) two) (o.div (o.mul zk z) q.sc)
    match q.tang with
    | [] => none
    | zk :: l => (minList o (v zk) (l.map v)).map (o.mul W)
  else if (← leq o z q.scn) then
    some (neg o (o.mul W (o.add (o.div (o.mul q.ss q.ss) two)
      (o.div (o.mul (o.sub z q.ss) g.sig) g.c))))
  else
    let r := o.sub q.Ts z
    some (o.mul W (o.sub (o.div (o.mul r r) two) sig2))

def hsum (y0 : α) : List (Nat × Int) → α → Option α
  | [], acc => some acc
  | p :: l, acc => do
    let w ← wid o g q (o.sub (o.ofFrac p.1 4) y0)
    match w with
    | none => hsum y0 l acc
    | some w => hsum y0 l (o.add acc (o.mul (o.ofFrac p.2 1) w))

def base (y0 : α) : Option α := do
  let a ← aneg o g q y0
  hsum o g q y0 layW a

/-- The mass on the vertical line at offset `t`. -/
def vline (t y0 : α) : Option α := do
  let u ← Lam o (o.add y0 (← hi o q t))
  let l ← Lam o (o.add y0 (← lo o q t))
  some (o.sub u l)

/-- The check at the point `(t, y0)`; points outside the height range are skipped. -/
def vert (ylo ymax t y0 : α) (two : Bool) : Option Bool := do
  if !(← leq o ylo y0) then some true
  else if !(← leq o y0 ymax) then some true
  else do
    let v ← base o g q y0
    let l ← vline o q t y0
    let v1 := o.add v l
    if two then do
      let r ← vline o q (o.add t (nat o 1)) y0
      o.le0 (o.add v1 r)
    else o.le0 v1

def allM {β : Type} (f : β → Option Bool) : List β → Bool
  | [] => true
  | a :: l => (f a == some true) && allM f l

def filterO {β : Type} (p : β → Option Bool) : List β → Option (List β)
  | [] => some []
  | a :: l => do
    let b ← p a
    let r ← filterO p l
    some (cond b (a :: r) r)

/-- Horizontal break lines `y0 = const`. -/
def horList (ymax ylo : α) : Option (List α) := do
  let H := o.ofFrac 3 2
  let h1 := layW.flatMap fun p =>
    [nat o 0, q.as_, q.ac, q.T].map fun e => o.sub (o.ofFrac p.1 4) e
  let h2 := [q.ss, q.scn, q.Ts].map fun e => o.sub (o.sub H q.off) e
  let h3 := q.tb.map fun z => o.sub (o.sub H q.off) z
  filterO (fun y => do if (← leq o ylo y) then leq o y ymax else some false)
    (h1 ++ h2 ++ h3 ++ [ylo, ymax])

/-- The break lines of one end of one chord. -/
def one (mid : α) (isHi : Bool) (sh : α) : Option (List (α × α)) := do
  let m := o.add mid sh
  let be ← if isHi then
      (do if (← leq o m q.tp) then some q.slR else some q.slL)
    else (do if (← leq o m (nat o 0)) then some q.slL else some q.slR)
  let v ← if isHi then hi o q m else lo o q m
  let al := o.sub v (o.mul be mid)
  some (((List.range 6).map fun (i : Nat) => o.ofFrac i 4).map fun L => (o.sub L al, neg o be))

/-- Sloped break lines `y0 = al + be * t` on the strip with midpoint `mid`. -/
def sloped (mid : α) (two : Bool) : Option (List (α × α)) := do
  let a ← one o q mid false (nat o 0)
  let c ← one o q mid true (nat o 0)
  if two then do
    let b ← one o q mid false (nat o 1)
    let d ← one o q mid true (nat o 1)
    some (a ++ c ++ b ++ d)
  else some (a ++ c)

def pairsAll {β : Type} (f : β → β → Option Bool) : List β → Bool
  | [] => true
  | a :: l => allM (f a) l && pairsAll f l

/-- All vertices of one strip `[ta, tb]`. -/
def strip (hor : List α) (ylo ymax ta tb : α) (two : Bool) : Bool :=
  match leq o tb ta with
  | some true => true
  | none => false
  | some false =>
    let mid := o.mul (o.add ta tb) (o.ofFrac 1 2)
    match sloped o q mid two with
    | none => false
    | some fs =>
      let chk (t y : α) := vert o g q ylo ymax t y two
      let inside (t : α) : Option Bool := do
        if (← lth o ta t) then lth o t tb else some false
      allM (fun t => allM (chk t) hor && allM (fun f => chk t (o.add f.1 (o.mul f.2 t))) fs
              |> some) [ta, tb]
      && allM (fun f => allM (fun y => do
            let t := o.div (o.sub y f.1) f.2
            if (← inside t) then chk t y else some true) hor |> some) fs
      && pairsAll (fun f f' => do
            let d := o.sub f.2 f'.2
            if (← o.le0 d) && (← o.le0 (neg o d)) then some true
            else
              let t := o.div (o.sub f'.1 f.1) d
              if (← inside t) then chk t (o.add f.1 (o.mul f.2 t)) else some true) fs

/-- The whole check for one angle. -/
def check : Bool :=
  match geo o g with
  | none => false
  | some q =>
    let ylo := neg o q.T
    let ymax := o.ofFrac 5 4
    match horList o q ymax ylo with
    | none => false
    | some hor =>
      let cuts := [neg o q.as_, o.sub q.ac (nat o 1), nat o 0, q.tp, o.sub (nat o 1) q.as_]
      (List.zipWith (fun u v => leq o u v == some true) cuts cuts.tail).all id
      && (List.range 4).all fun k =>
        match cuts[k]?, cuts[k + 1]? with
        | some ta, some tb => strip o g q hor ylo ymax ta tb (k == 0)
        | _, _ => false

/-! ### Exact rationals -/

structure Fr where
  n : Int
  d : Nat

def Fr.mk' (n : Int) (d : Nat) : Fr :=
  let g := Nat.gcd n.natAbs d
  ⟨Int.tdiv n g, d / g⟩

def frOps : Ops Fr where
  ofFrac n d := Fr.mk' n d
  add a b := Fr.mk' (a.n * b.d + b.n * a.d) (a.d * b.d)
  sub a b := Fr.mk' (a.n * b.d - b.n * a.d) (a.d * b.d)
  mul a b := Fr.mk' (a.n * b.n) (a.d * b.d)
  div a b := Fr.mk' (a.n * b.d * b.n.sign) (a.d * b.n.natAbs)
  le0 a := if a.d = 0 then none else some (decide (a.n ≤ 0))

/-- The angle with `tan(θ/2) = p/r`, enlarged by `2 δ = dn/dd`. -/
def angleData (p r dn dd : Nat) : Ang Fr :=
  let M : Nat := r * r + p * p
  { c := Fr.mk' ((r * r : Nat) - (p * p : Nat)) M
    s := Fr.mk' (2 * r * p : Nat) M
    a := Fr.mk' (dd + dn : Nat) dd
    sig := Fr.mk' dd (dd + dn)
    ntan := 6 }

end SquareCover.Layer.Side

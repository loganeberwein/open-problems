import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side

abbrev Poly := List Int
def padd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q
def pneg (p : Poly) : Poly := p.map (-·)
def pscale (a : Int) (p : Poly) : Poly := p.map (a * ·)
def pmul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)
def pzero (p : Poly) : Bool := p.all (· == 0)
/-- Division by `1 + e t²` (`e = ±1`) when exact. -/
def pdiv2 (e : Int) (p : Poly) : Option Poly :=
  let rec go : Poly → Int → Int → Option Poly
    | [], c0, c1 => if c0 == 0 && c1 == 0 then some [] else none
    | a :: l, c0, c1 =>
      let q := a - c0
      if l.length < 2 then
        if q == 0 then go l c1 0 else none
      else (go l c1 (e * q)).map (q :: ·)
  go p 0 0
def pcontent (p : Poly) : Nat := p.foldl (fun g a => Nat.gcd g a.natAbs) 0
def trim : Poly → Poly
  | [] => []
  | a :: l => match trim l with
    | [] => if a == 0 then [] else [a]
    | l' => a :: l'

structure Rf where
  n : Poly
  d : Poly

def strip2 : Nat → Int → Poly → Poly → Poly × Poly
  | 0, _, n, d => (n, d)
  | k + 1, e, n, d =>
    match pdiv2 e n, pdiv2 e d with
    | some n', some d' => strip2 k e n' d'
    | _, _ => (n, d)
def stript : Poly → Poly → Poly × Poly
  | 0 :: n, 0 :: d => stript n d
  | n, d => (n, d)

def Rf.mk' (n d : Poly) : Rf :=
  let n := trim n
  let d := trim d
  if n.isEmpty then ⟨[], [1]⟩ else
  let (n, d) := stript n d
  let (n, d) := strip2 20 1 n d
  let (n, d) := strip2 20 (-1) n d
  let g : Int := Nat.gcd (pcontent n) (pcontent d)
  ⟨n.map (·.tdiv g), d.map (·.tdiv g)⟩

/-- Sign on `0 < t ≤ 1/50` by dominance of the lowest term: `some 1`, `some (-1)`, `some 0`. -/
def psign : Poly → Option Int
  | [] => some 0
  | 0 :: l => psign l
  | a :: l =>
    -- `|a| * 50^m > Σ |a_j| 50^(m - j)`
    let tail := l.foldl (fun (acc : Nat × Nat) b => (acc.1 * 50 + b.natAbs, acc.2 * 50)) (0, 1)
    if a.natAbs * tail.2 > tail.1 then some a.sign else none

def rfOps : Ops Rf where
  ofFrac n d := Rf.mk' [n] [(d : Int)]
  add a b := if a.d == b.d then Rf.mk' (padd a.n b.n) a.d
    else Rf.mk' (padd (pmul a.n b.d) (pmul b.n a.d)) (pmul a.d b.d)
  sub a b := if a.d == b.d then Rf.mk' (padd a.n (pneg b.n)) a.d
    else Rf.mk' (padd (pmul a.n b.d) (pneg (pmul b.n a.d))) (pmul a.d b.d)
  mul a b := Rf.mk' (pmul a.n b.n) (pmul a.d b.d)
  div a b := Rf.mk' (pmul a.n b.d) (pmul a.d b.n)
  le0 a := do
    let sn ← psign a.n
    let sd ← psign a.d
    if sd == 0 then none else some (decide (sn * sd ≤ 0))

def angleSym : Ang Rf :=
  { c := Rf.mk' [1, 0, -1] [1, 0, 1], s := Rf.mk' [0, 2] [1, 0, 1]
    a := Rf.mk' [1] [1], sig := Rf.mk' [1] [1], ntan := 1 }

/-! ### The check cut into pieces small enough for the kernel -/

structure SD where
  q : Geo Rf
  hor : List Rf
  ylo : Rf
  ymax : Rf
  cuts : List Rf

def symData : Option SD :=
  match geo rfOps angleSym with
  | none => none
  | some q =>
    let ylo := neg rfOps q.T
    let ymax := rfOps.ofFrac 5 4
    match horList rfOps q ymax ylo with
    | none => none
    | some hor => some ⟨q, hor, ylo, ymax,
        [neg rfOps q.as_, rfOps.sub q.ac (nat rfOps 1), nat rfOps 0, q.tp,
          rfOps.sub (nat rfOps 1) q.as_]⟩

def headerSym : Bool :=
  match symData with
  | none => false
  | some d => (List.zipWith (fun u v => leq rfOps u v == some true) d.cuts d.cuts.tail).all id

def stripSym (k : Nat) : Bool :=
  match symData with
  | none => false
  | some d =>
    match d.cuts[k]?, d.cuts[k + 1]? with
    | some ta, some tb => strip rfOps angleSym d.q d.hor d.ylo d.ymax ta tb (k == 0)
    | _, _ => false

theorem check_of_pieces (h : headerSym = true) (s : ∀ k, k < 4 → stripSym k = true) :
    check rfOps angleSym = true := by
  unfold headerSym stripSym symData at *
  unfold check
  cases hg : geo rfOps angleSym with
  | none => simp [hg] at h
  | some q =>
    simp only [hg] at h s ⊢
    cases hh : horList rfOps q (rfOps.ofFrac 5 4) (neg rfOps q.T) with
    | none => simp [hh] at h
    | some hor =>
      simp only [hh] at h s ⊢
      rw [h, Bool.true_and, List.all_eq_true]
      intro k hk
      have hk' := List.mem_range.1 hk
      match k, hk' with
      | 0, _ => exact s 0 (by decide)
      | 1, _ => exact s 1 (by decide)
      | 2, _ => exact s 2 (by decide)
      | 3, _ => exact s 3 (by decide)

/-! The first strip, which has two vertical lines and is by far the largest. -/

def chkF (d : SD) (t y : Rf) : Option Bool := vert rfOps angleSym d.q d.ylo d.ymax t y true

def inside (ta tb t : Rf) : Option Bool := do
  if (← lth rfOps ta t) then lth rfOps t tb else some false

def vA (d : SD) (fs : List (Rf × Rf)) (t : Rf) : Bool :=
  allM (chkF d t) d.hor && allM (fun f => chkF d t (rfOps.add f.1 (rfOps.mul f.2 t))) fs

def vB (d : SD) (ta tb : Rf) (f : Rf × Rf) : Bool :=
  allM (fun y => do
    let t := rfOps.div (rfOps.sub y f.1) f.2
    if (← inside ta tb t) then chkF d t y else some true) d.hor

def vC (d : SD) (ta tb : Rf) (f f' : Rf × Rf) : Option Bool := do
  let e := rfOps.sub f.2 f'.2
  if (← rfOps.le0 e) && (← rfOps.le0 (neg rfOps e)) then some true
  else
    let t := rfOps.div (rfOps.sub f'.1 f.1) e
    if (← inside ta tb t) then chkF d t (rfOps.add f.1 (rfOps.mul f.2 t)) else some true

def first (F : SD → Rf → Rf → List (Rf × Rf) → Bool) : Bool :=
  match symData with
  | none => false
  | some d =>
    match d.cuts[0]?, d.cuts[1]? with
    | some ta, some tb =>
      match leq rfOps tb ta,
          sloped rfOps d.q (rfOps.mul (rfOps.add ta tb) (rfOps.ofFrac 1 2)) true with
      | some false, some fs => F d ta tb fs
      | _, _ => false
    | _, _ => false

def pairsHead {β : Type} (f : β → β → Option Bool) : Nat → List β → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | m + 1, a :: l => allM (f a) l && pairsHead f m l

theorem pairs_split {β : Type} (f : β → β → Option Bool) (m : Nat) (l : List β)
    (h : pairsHead f m l = true) (r : pairsAll f (l.drop m) = true) : pairsAll f l = true := by
  induction m generalizing l with
  | zero => simpa using r
  | succ m ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      rw [pairsHead, Bool.and_eq_true] at h
      rw [pairsAll, Bool.and_eq_true]
      exact ⟨h.1, ih l h.2 (by simpa using r)⟩

theorem allM_split {β : Type} (f : β → Option Bool) (m : Nat) (l : List β)
    (h : allM f (l.take m) = true) (r : allM f (l.drop m) = true) : allM f l = true := by
  induction m generalizing l with
  | zero => simpa using r
  | succ m ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      rw [List.take_succ_cons, allM, Bool.and_eq_true] at h
      rw [allM, Bool.and_eq_true]
      exact ⟨h.1, ih l h.2 (by simpa using r)⟩

/-- Pieces of the first strip. -/
def pA0 : Bool := first fun d ta _ fs => vA d fs ta
def pA1 : Bool := first fun d _ tb fs => vA d fs tb
def pB (lo n : Nat) : Bool := first fun d ta tb fs =>
  allM (fun f => some (vB d ta tb f)) ((fs.drop lo).take n)
def pC (lo n : Nat) : Bool := first fun d ta tb fs => pairsHead (vC d ta tb) n (fs.drop lo)
def pCrest (lo : Nat) : Bool := first fun d ta tb fs => pairsAll (vC d ta tb) (fs.drop lo)
def pBrest (lo : Nat) : Bool := first fun d ta tb fs =>
  allM (fun f => some (vB d ta tb f)) (fs.drop lo)

theorem strip0_of_pieces (a0 : pA0 = true) (a1 : pA1 = true)
    (b0 : pB 0 6 = true) (b1 : pB 6 6 = true) (b2 : pB 12 6 = true) (b3 : pBrest 18 = true)
    (c0 : pC 0 3 = true) (c1 : pC 3 4 = true) (c2 : pC 7 6 = true) (c3 : pCrest 13 = true) :
    stripSym 0 = true := by
  unfold pA0 pA1 pB pBrest pC pCrest first at *
  unfold stripSym
  cases hd : symData with
  | none => simp [hd] at a0
  | some d =>
    simp only [hd] at *
    cases h0 : d.cuts[0]? with
    | none => simp [h0] at a0
    | some ta =>
      cases h1 : d.cuts[0 + 1]? with
      | none => rw [Nat.zero_add] at h1; simp [h0, h1] at a0
      | some tb =>
        rw [Nat.zero_add] at h1
        simp only [h0, h1] at *
        unfold strip
        rw [show ((0 : Nat) == 0) = true from rfl]
        cases hl : leq rfOps tb ta with
        | none => simp [hl] at a0
        | some v =>
          cases v with
          | true => rfl
          | false =>
            cases hs : sloped rfOps d.q (rfOps.mul (rfOps.add ta tb) (rfOps.ofFrac 1 2)) true with
            | none => simp [hl, hs] at a0
            | some fs =>
              simp only [hl, hs] at *
              rw [Bool.and_eq_true, Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · show (some (vA d fs ta) == some true) && ((some (vA d fs tb) == some true) && true)
                  = true
                rw [a0, a1]; rfl
              · show allM (fun f => some (vB d ta tb f)) fs = true
                refine allM_split _ 6 _ (by simpa using b0) (allM_split _ 6 _ (by simpa using b1) ?_)
                rw [List.drop_drop]
                refine allM_split _ 6 _ (by simpa using b2) ?_
                rw [List.drop_drop]; simpa using b3
              · show pairsAll (vC d ta tb) fs = true
                refine pairs_split _ 3 _ (by simpa using c0) (pairs_split _ 4 _ (by simpa using c1) ?_)
                rw [List.drop_drop]
                refine pairs_split _ 6 _ (by simpa using c2) ?_
                rw [List.drop_drop]; simpa using c3

end SquareCover.Layer.Side

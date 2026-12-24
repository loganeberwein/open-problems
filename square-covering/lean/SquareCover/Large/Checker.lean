/-
  Integer checker for tilt `t = tan(θ/2)` in `[61/2048, 849/2048]`. All coordinates are in units
  of `1/D`. The right-hand sides are exact; only chord endpoints are rounded, outward.
-/
import Init

namespace SquareCover.Large

def D : Int := 4294967296          -- 2^32
def Q1 : Int := 1073741824         -- D/4
def Q2 : Int := 2147483648         -- D/2
def Q3 : Int := 3221225472         -- 3D/4

def imax (a b : Int) : Int := if a ≤ b then b else a
def imin (a b : Int) : Int := if a ≤ b then a else b
/-- floor and ceiling division by a positive number -/
def fdiv (a b : Int) : Int := Int.ediv a b
def cdiv (a b : Int) : Int := -(Int.ediv (-a) b)

def cl (x : Int) : Int := imax 0 (imin x Q1)
/-- `100 D Λ(x/D)` -/
def lam (x : Int) : Int := 53 * cl x + 45 * cl (x - Q1) + 28 * cl (x - Q2)
/-- `100 D Λᶜ(x/D)` -/
def lamc (x : Int) : Int := 41 * cl x + 45 * cl (x - Q1) + 28 * cl (x - Q2)
def dens (first : Bool) (x : Int) : Int := cond first (lamc x) (lam x)

/-- Mass on the line at signed distance `d` (units `1/D`) of the rectangle with half widths `a`
(along `(C,S)/M`) and `b`, centre height `y`. -/
def chord (first : Bool) (C S M a b d y : Int) : Int :=
  let lo := y + imax (fdiv (-(a * M) - d * C) S) (fdiv (d * S - b * M) C)
  let hi := y + imin (cdiv (a * M - d * C) S) (cdiv (d * S + b * M) C)
  imax 0 (dens first hi - dens first lo)

/-- Sum over `n` consecutive lines, the first being line number `j`. -/
def lines (mark : Bool) (C S M a b x y : Int) : Nat → Int → Int
  | 0, _ => 0
  | n + 1, j => chord (mark && decide (j = 0)) C S M a b (j * D - x) y + lines mark C S M a b x y n (j + 1)

def phi (u : Int) : Int := if u ≤ 0 then 0 else u * u
/-- `2 S C D² × (area below height z)`; `z`, `p`, `q` in units `1/(D M)`. -/
def area (z p q : Int) : Int := phi z - phi (z - p) - phi (z - q) + phi (z - p - q)

/-- `200 S C D² × (A/w + E)` where `(100 ka)` is the weight of `A`. -/
def rhs (ka low p q M : Int) : Int :=
  ka * area (-low) p q + 26 * area (D * M - low) p q + 24 * area (Q3 * M - low) p q
    - 50 * area (Q1 * M - low) p q

def accept (kindC : Bool) (t x y dt dx dy : Int) : Bool :=
  let M := D * D + t * t
  let C := D * D - t * t
  let S := 2 * t * D
  let rot := cdiv (2 * dt * (dx + dy)) D
  let m1 := dt + cdiv (dx * C + dy * S) M + rot
  let m2 := dt + cdiv (dx * S + dy * C) M + rot
  let a := Q2 + m1
  let b := Q2 + m2
  let am := Q2 - m1
  let bm := Q2 - m2
  let ex := cdiv (a * C + b * S) M
  let ey := cdiv (a * S + b * C) M
  let j0 := cdiv (x - ex) D
  let j1 := fdiv (x + ex) D
  let pos : Bool := !(decide (am ≤ 0)) && !(decide (bm ≤ 0))
  let low := y * M - (am * S + bm * C)
  let p := 2 * am * S
  let q := 2 * bm * C
  cond kindC
    (decide (ex ≤ x) && decide (ey ≤ y) ||
      (let j0' := imax j0 0
       let T1 := lines true C S M a b x y (j1 - j0' + 1).toNat j0'
       decide (T1 = 0) ||
        (let i0 := imax (cdiv (y - ey) D) 0
         let i1 := fdiv (y + ey) D
         let T2 := lines true S C M a b y x (i1 - i0 + 1).toNat i0
         decide (T2 = 0) ||
          pos &&
            (let lowx := x * M - (am * C + bm * S)
             decide ((T1 + T2) * (2 * S * C * D) ≤
               rhs 50 low p q M + rhs 50 lowx (2 * am * C) (2 * bm * S) M)))))
    (let T := lines false C S M a b x y (j1 - j0 + 1).toNat j0
     decide (T = 0) || pos && decide (T * (2 * S * C * D) ≤ rhs 100 low p q M))

/-- Bisection, the `t` direction weighted by 2. -/
def ver (kindC : Bool) : Nat → Int → Int → Int → Int → Int → Int → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, t, x, y, dt, dx, dy =>
    accept kindC t x y dt dx dy ||
    (if decide (dx ≤ 2 * dt) && decide (dy ≤ 2 * dt) then
      let h := Int.ediv dt 2
      decide (2 * h = dt) && ver kindC n (t - h) x y h dx dy && ver kindC n (t + h) x y h dx dy
    else if decide (dy ≤ dx) then
      let h := Int.ediv dx 2
      decide (2 * h = dx) && ver kindC n t (x - h) y dt h dy && ver kindC n t (x + h) y dt h dy
    else
      let h := Int.ediv dy 2
      decide (2 * h = dy) && ver kindC n t x (y - h) dt dx h && ver kindC n t x (y + h) dt dx h)

end SquareCover.Large

/-
  Kernel check for line measures on the quarter grid: one box of (offset, tilt) is tested for all
  translates by quarters and several measures at once.  Mirrors `lines.cpp`. Core Lean only.
  Lengths are in units 2^-24 (`U`), tilts `tan (θ/2)` in units 2^-20 (`TU`).
-/
namespace SquareCover.Lines

/-- Evaluate `n` before passing it on (the kernel is lazy). -/
@[inline] def force (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

structure Tab where
  WV : Nat  -- digit `(a,b)`: density on the segment `b` of the line `x = a/4`
  CV : Nat  -- digit `(a,b)`: mass of that line below `b/4`
  WH : Nat  -- the same for the lines `y = b/4`
  CH : Nat
  G : Nat   -- guard bits
  L : Nat   -- guard bits plus limits

/-- `packed mass below z` for all translates: `z` has offset 16 quarters, line index `i` offset 4.
`(mi, mj)` are the strides of line index and position in the table. -/
def below (C W mi mj i z : Nat) : Nat :=
  force (48 * (i * mi + (z / 4194304 - 12) * mj)) fun s =>
    (C >>> s) + (W >>> s) * (z % 4194304)

def ceil (a b : Nat) : Nat := (a + (b - 1)) / b

/-- Chords of lines `i, i-1, …, 1` (true index `i - 4`), accumulated in `pos`, `neg`. -/
def chords (C W mi mj P R Dn hu hv x y : Nat) : Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | 0, pos, neg, k => k pos neg
  | i + 1, pos, neg, k =>
    force ((i + 1) * 4194304) fun a =>
    force (max ((67108864 * R + P * (x + 16777216) - (P * a + hu * Dn)) / R)
      ((67108864 * P + R * a - (R * (x + 16777216) + hv * Dn)) / P)) fun lo =>
    force (min (ceil (67108864 * R + hu * Dn + P * (x + 16777216) - P * a) R)
      (ceil (67108864 * P + R * a + hv * Dn - R * (x + 16777216)) P)) fun hi =>
    match Nat.ble hi lo with
    | true => chords C W mi mj P R Dn hu hv x y i pos neg k
    | false =>
      force (pos + below C W mi mj (i + 1) (y + hi)) fun pos' =>
      force (neg + below C W mi mj (i + 1) (y + lo)) fun neg' =>
      chords C W mi mj P R Dn hu hv x y i pos' neg' k

/-- The box with centre `(x, y, t)` and half widths `(dx, dy, dt)`. -/
def boxOK (T : Tab) (x y t dx dy dt : Nat) : Bool :=
  force (1099511627776 - t * t) fun C =>
  force (2097152 * t) fun S =>
  force (1099511627776 + t * t) fun D =>
  force (8388608 + 16 * dt + ceil (C * dx + S * dy) D) fun hu =>
  force (8388608 + 16 * dt + ceil (S * dx + C * dy) D) fun hv =>
  chords T.CV T.WV 56 1 C S D hu hv x y 8 0 0 fun p n =>
  chords T.CH T.WH 1 56 S C D hu hv y x 8 p n fun p n =>
    Nat.beq (Nat.land (T.L + n - p) T.G) T.G

/-- Read the tree (base 4 digits, preorder) and test the leaves; the rest of the digits goes to `k`.
A cut needs an even half width: with an odd one the two halves would leave a gap. -/
def run (T : Tab) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, x, y, t, dx, dy, dt, c, k =>
    force (c / 4) fun c' =>
    match c % 4 with
    | 0 => match boxOK T x y t dx dy dt with
      | true => k c'
      | false => false
    | 1 => force (dt / 2) fun h => force (t - h) fun a => force (t + h) fun b => match Nat.beq (dt % 2) 0 with
      | true => run T f x y a dx dy h c' fun c => run T f x y b dx dy h c k
      | false => false
    | 2 => force (dx / 2) fun h => force (x - h) fun a => force (x + h) fun b => match Nat.beq (dx % 2) 0 with
      | true => run T f a y t h dy dt c' fun c => run T f b y t h dy dt c k
      | false => false
    | _ => force (dy / 2) fun h => force (y - h) fun a => force (y + h) fun b => match Nat.beq (dy % 2) 0 with
      | true => run T f x a t dx h dt c' fun c => run T f x b t dx h dt c k
      | false => false

/-! ### Small tilts, in coordinates `x = u sin θ` near a grid line -/

/-- Data of a tilt interval `[a, b]`: lower/upper bounds of `sin`, `cos`, `tan`, `1/(2 cos)`, and `t/2`. -/
structure Tl where
  sa : Nat
  sb : Nat
  ca : Nat
  cb : Nat
  ta : Nat
  tb : Nat
  ic : Nat
  hb : Nat

/-- Adds the chords of the lines `i, i-1, …, 1` (true index `p = i - 4`; `near`: `|p| ≤ 2`, otherwise
`-1 ≤ p ≤ 2`). The offset point is in `[za, zb]`, scaled coordinate `[ua, ub]`, the other coordinate
in `[ya, yb]`. All chord ends carry the offset `2^26`. -/
def chords3 (T : Tl) (C W mi mj : Nat) (vert near : Bool) (za zb ua ub ya yb : Nat) :
    Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | 0, pos, neg, k => k pos neg
  | i + 1, pos, neg, k =>
    match (cond near (Nat.ble 2 (i + 1)) (Nat.ble 3 (i + 1))) && Nat.ble (i + 1) 6 with
    | false => chords3 T C W mi mj vert near za zb ua ub ya yb i pos neg k
    | true =>
      force ((i + 1) * 4194304) fun a =>
      -- 2^26 + lower and upper bounds of tan * d, d = a - 2^24 - z
      force (cond (Nat.ble (16777216 + zb) a) (67108864 + T.ta * (a - (16777216 + zb)) / 16777216)
        (67108864 - ceil (T.tb * (16777216 + zb - a)) 16777216)) fun da =>
      force (cond (Nat.ble (16777216 + za) a) (67108864 + ceil (T.tb * (a - (16777216 + za))) 16777216)
        (67108864 - T.ta * (16777216 + za - a) / 16777216)) fun db =>
      force (cond vert (da - T.ic) (134217728 - db - T.ic)) fun lo =>
      force (cond vert (db + T.ic) (134217728 - da + T.ic)) fun hi =>
      force (cond (near && cond vert (Nat.beq i 1) (Nat.beq i 5))
        (cond vert (max lo (67108864 + T.ca * ua / 16777216 - T.hb))
          (max lo (67108864 - T.hb - ceil (T.cb * ub) 16777216))) lo) fun lo =>
      force (cond (near && cond vert (Nat.beq i 5) (Nat.beq i 1))
        (cond vert (min hi (67108864 + T.hb + ceil (T.cb * ub) 16777216))
          (min hi (67108864 + T.hb - T.ca * ua / 16777216))) hi) fun hi =>
      match Nat.ble hi lo with
      | true => chords3 T C W mi mj vert near za zb ua ub ya yb i pos neg k
      | false =>
        force (pos + below C W mi mj (i + 1) (yb + hi)) fun pos' =>
        force (neg + below C W mi mj (i + 1) (ya + lo)) fun neg' =>
        chords3 T C W mi mj vert near za zb ua ub ya yb i pos' neg' k

/-- Range of one coordinate: near a grid line `u sin`, otherwise clipped at distance `sin / 2`. -/
def coord (T : Tl) (near : Bool) (a b : Nat) (k : Nat → Nat → Bool) : Bool :=
  match near with
  | true => force (T.sa * a / 16777216) fun x => force (ceil (T.sb * b) 16777216) fun y => k x y
  | false => force (max a (T.sa / 2)) fun x => force (min b (4194304 - T.sa / 2)) fun y =>
    match Nat.ble x y with
    | true => k x y
    | false => true

def box3OK (P : Tab) (kx ky : Bool) (xa xb ya yb ta tb : Nat) : Bool :=
  force (ta * ta) fun a2 => force (tb * tb) fun b2 =>
  force (2097152 * ta * 16777216 / (1099511627776 + a2)) fun sa =>
  force (ceil (2097152 * tb * 16777216) (1099511627776 + b2)) fun sb =>
  force ((1099511627776 - b2) * 16777216 / (1099511627776 + b2)) fun ca =>
  force (ceil ((1099511627776 - a2) * 16777216) (1099511627776 + a2)) fun cb =>
  force (2097152 * ta * 16777216 / (1099511627776 - a2)) fun tta =>
  force (ceil (2097152 * tb * 16777216) (1099511627776 - b2)) fun ttb =>
  force (ceil ((1099511627776 + b2) * 16777216) (2 * (1099511627776 - b2))) fun ic =>
  force (8 * tb) fun hb =>
  coord ⟨sa, sb, ca, cb, tta, ttb, ic, hb⟩ kx xa xb fun x0 x1 =>
  coord ⟨sa, sb, ca, cb, tta, ttb, ic, hb⟩ ky ya yb fun y0 y1 =>
  chords3 ⟨sa, sb, ca, cb, tta, ttb, ic, hb⟩ P.CV P.WV 56 1 true kx x0 x1 xa xb y0 y1 8 0 0 fun p n =>
  chords3 ⟨sa, sb, ca, cb, tta, ttb, ic, hb⟩ P.CH P.WH 1 56 false ky y0 y1 ya yb x0 x1 8 p n fun p n =>
    Nat.beq (Nat.land (P.L + n - p) P.G) P.G

def run3 (P : Tab) (kx ky : Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, xa, xb, ya, yb, ta, tb, c, k =>
    force (c / 4) fun c' =>
    match c % 4 with
    | 0 => match box3OK P kx ky xa xb ya yb ta tb with
      | true => k c'
      | false => false
    | 1 => force ((ta + tb) / 2) fun m =>
        run3 P kx ky f xa xb ya yb ta m c' fun c => run3 P kx ky f xa xb ya yb m tb c k
    | 2 => force ((xa + xb) / 2) fun m =>
        run3 P kx ky f xa m ya yb ta tb c' fun c => run3 P kx ky f m xb ya yb ta tb c k
    | _ => force ((ya + yb) / 2) fun m =>
        run3 P kx ky f xa xb ya m ta tb c' fun c => run3 P kx ky f xa xb m yb ta tb c k

end SquareCover.Lines

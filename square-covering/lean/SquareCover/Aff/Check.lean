/-
  Second-order box check for measures made of line segments and cells on the quarter grid.
  Core Lean only.  Lengths in units 2^-24 (`U`), `t = tan (θ/2)` in units 2^-20 (`TU`), masses in units 1/(W U).
  One box tests all translates by quarters at once (48-bit digits).  See Section H of the notes for the soundness proof.
-/
namespace SquareCover.Aff

@[inline] def force (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | m + 1 => f (m + 1)
@[inline] def forceI (z : Int) (f : Int → α) : α := match z with
  | .ofNat n => force n fun n => f (.ofNat n)
  | .negSucc n => force n fun n => f (.negSucc n)

/-- Floor of `z / U`. -/
def fl (z : Int) : Int := match z with
  | .ofNat n => .ofNat (n / 16777216)
  | .negSucc n => .negSucc (n / 16777216)

/-- `a + x ξ + y η + t τ` with `ξ, η, τ ∈ [-1,1]`. -/
structure Fm where
  a : Int
  x : Int
  y : Int
  t : Int

def mkF (a x y t : Int) (k : Fm → Bool) : Bool :=
  forceI a fun a => forceI x fun x => forceI y fun y => forceI t fun t => k ⟨a, x, y, t⟩

def Fm.S (f : Fm) : Nat := f.x.natAbs + f.y.natAbs + f.t.natAbs

/-- `|φ(t) - (m + h τ)| ≤ d` for a function that is convex or concave on the interval; `a`, `b`, `m` are the
floors of its values at the ends and at the middle. -/
def enc (a b m : Nat) (k : Nat → Int → Nat → Bool) : Bool :=
  force m fun m =>
  forceI (Int.subNatNat b a) fun e =>
  forceI (match e with | .ofNat n => .ofNat (n / 2) | .negSucc n => .negSucc (n / 2)) fun h =>
  force ((Int.subNatNat (a + b) (2 * m)).natAbs / 2 + 4) fun d => k m h d

/-- `φ(t) (e + w ξ) = a + x ξ + t τ ± r`. -/
def prod (m : Nat) (h : Int) (d : Nat) (e : Int) (w : Nat) (k : Int → Int → Int → Nat → Bool) : Bool :=
  forceI (fl (Int.mul (.ofNat m) e)) fun a => forceI (.ofNat (m * w / 16777216)) fun x =>
  forceI (fl (Int.mul h e)) fun t =>
  force ((h.natAbs * w + d * (e.natAbs + w)) / 16777216 + 4) fun r => k a x t r

structure Tab where
  WV : Nat
  CV : Nat
  WH : Nat
  CH : Nat
  G : Nat
  L : Nat
  cells : List (List (Nat × Nat))   -- rows `j`, columns `i`: packed positive and negative parts of `ρ - λ`

structure Acc where
  p0 : Nat
  n0 : Nat
  px : Nat
  nx : Nat
  py : Nat
  ny : Nat
  pt : Nat
  nt : Nat

def addC (w : Nat) (c : Int) (p n : Nat) (k : Nat → Nat → Bool) : Bool := match c with
  | .ofNat 0 => k p n
  | .ofNat (c + 1) => force (p + w * (c + 1)) fun p => k p n
  | .negSucc c => force (n + w * (c + 1)) fun n => k p n

/-- Lower end of the quarter of `z`, counted from `-1`. -/
def qt (z : Int) : Nat := (Int.add z 16777216).toNat / 4194304

/-- Adds the packed mass below the form `f` (upper end) or subtracts it (`up = false`); constant bound `z` if `cst`.
Range test: all values lie in one quarter `[Q j, Q (j + 1)]`, `j ≤ 9`, counted from `-2^24`. -/
def endp (C W mi mj i : Nat) (up cst : Bool) (f : Fm) (z : Int) (A : Acc) (k : Acc → Bool) : Bool :=
  force (cond cst 0 f.S) fun S =>
  forceI (Int.sub (Int.add (cond cst z f.a) 16777216) (.ofNat S)) fun lo => match lo with
  | .negSucc _ => false
  | .ofNat lo =>
    force (lo / 4194304) fun j => match Nat.ble (lo + 2 * S) (4194304 * (j + 1)) && Nat.ble j 9 with
    | false => false
    | true =>
      force (48 * (i * mi + j * mj)) fun s =>
      force (W >>> s) fun w =>
      force (cond up A.p0 A.n0 + ((C >>> s) + w * (lo + S - 4194304 * j))) fun b =>
      match cst with
      | true => match up with
        | true => k { A with p0 := b }
        | false => k { A with n0 := b }
      | false => match up with
        | true => addC w f.x A.px A.nx fun px nx => addC w f.y A.py A.ny fun py ny => addC w f.t A.pt A.nt fun pt nt =>
            k ⟨b, A.n0, px, nx, py, ny, pt, nt⟩
        | false => addC w f.x A.nx A.px fun nx px => addC w f.y A.ny A.py fun ny py => addC w f.t A.nt A.pt fun nt pt =>
            k ⟨A.p0, b, px, nx, py, ny, pt, nt⟩

def imin (a b : Int) : Int := match Int.sub b a with
  | .ofNat _ => a
  | .negSucc _ => b
def imax (a b : Int) : Int := match Int.sub b a with
  | .ofNat _ => b
  | .negSucc _ => a
def nn (a : Int) : Bool := match a with
  | .ofNat _ => true
  | .negSucc _ => false

/-- One line: upper forms `h1, h2` and lower forms `l1, l2` of the chord. -/
def chord (C W mi mj i : Nat) (h1 h2 l1 l2 : Fm) (A : Acc) (k : Acc → Bool) : Bool :=
  force h1.S fun s1 => force h2.S fun s2 => force l1.S fun r1 => force l2.S fun r2 =>
  match nn (Int.sub (Int.sub h1.a h2.a) 1), nn (Int.sub (Int.sub l2.a l1.a) 1) with
  | bh, bl =>
    (fun h l sh sl =>
      match nn (Int.sub (Int.sub h.a l.a) (.ofNat ((Int.sub h.x l.x).natAbs + (Int.sub h.y l.y).natAbs + (Int.sub h.t l.t).natAbs))) with
      | true =>
        forceI (Int.add h.a (.ofNat sh)) fun u => forceI (Int.sub l.a (.ofNat sl)) fun d =>
        endp C W mi mj i true (!(Nat.beq (qt u) (qt (Int.sub h.a (.ofNat sh))))) h u A fun A =>
        endp C W mi mj i false (!(Nat.beq (qt d) (qt (Int.add l.a (.ofNat sl))))) l d A k
      | false =>
        forceI (imin (Int.add h1.a (.ofNat s1)) (Int.add h2.a (.ofNat s2))) fun u =>
        forceI (imax (Int.sub l1.a (.ofNat r1)) (Int.sub l2.a (.ofNat r2))) fun d =>
        match nn (Int.sub d u) with
        | true => k A
        | false => endp C W mi mj i true true h u A fun A => endp C W mi mj i false true l d A k)
    (cond bh h2 h1) (cond bl l2 l1) (cond bh s2 s1) (cond bl r2 r1)

def neg (b : Bool) (z : Int) : Int := cond b (Int.neg z) z

/-- `al + (a + t τ) ± (q0 + qx ξ' + qt τ) ± r`, where `ξ'` is `ξ` for vertical lines and `η` for horizontal ones. -/
def mkE (vert : Bool) (al : Fm) (a t q0 qx qt r : Int) (k : Fm → Bool) : Bool := match vert with
  | true => mkF (Int.add (Int.add al.a a) (Int.add q0 r)) (Int.add al.x qx) al.y (Int.add al.t (Int.add t qt)) k
  | false => mkF (Int.add (Int.add al.a a) (Int.add q0 r)) al.x (Int.add al.y qx) (Int.add al.t (Int.add t qt)) k

structure En where
  m : Nat
  h : Int
  d : Nat

/-- Chords of the lines `i-1, …, 0` (true index `i' - 3`) for tilts `≥ 1/16`. -/
def linesR (C W mi mj : Nat) (vert : Bool) (A1 A2 B1 B2 : En) (al : Fm) (ral : Nat) (c : Int) (w : Nat) :
    Nat → Acc → (Acc → Bool) → Bool
  | 0, A, k => k A
  | i + 1, A, k =>
    forceI (Int.sub (Int.add c 12582912) (.ofNat (4194304 * i))) fun e =>
    prod B2.m B2.h B2.d e w fun q0 qx qt r => force (r + A2.d + ral) fun r =>
    mkE vert al (.ofNat A2.m) A2.h (neg vert q0) (neg vert qx) (neg vert qt) (.ofNat r) fun h1 =>
    mkE vert al (Int.neg (.ofNat A2.m)) (Int.neg A2.h) (neg vert q0) (neg vert qx) (neg vert qt) (Int.neg (.ofNat r)) fun l1 =>
    prod B1.m B1.h B1.d e w fun q0 qx qt r => force (r + A1.d + ral) fun r =>
    mkE vert al (.ofNat A1.m) A1.h (neg (!vert) q0) (neg (!vert) qx) (neg (!vert) qt) (.ofNat r) fun h2 =>
    mkE vert al (Int.neg (.ofNat A1.m)) (Int.neg A1.h) (neg (!vert) q0) (neg (!vert) qx) (neg (!vert) qt) (Int.neg (.ofNat r)) fun l2 =>
    chord C W mi mj i h1 h2 l1 l2 A fun A => linesR C W mi mj vert A1 A2 B1 B2 al ral c w i A k

/-- Small tilts, offset not near a grid line: the lines `-1, 0, 1, 2` (`i' = 2, …, 5`). -/
def linesM (C W mi mj : Nat) (vert : Bool) (A2 B2 : En) (al : Fm) (ral : Nat) (c : Int) (w : Nat) :
    Nat → Acc → (Acc → Bool) → Bool
  | 0, A, k => k A
  | n + 1, A, k =>
    forceI (Int.sub (Int.add c 4194304) (.ofNat (4194304 * n))) fun e =>
    prod B2.m B2.h B2.d e w fun q0 qx qt r => force (r + A2.d + ral) fun r =>
    mkE vert al (.ofNat A2.m) A2.h (neg vert q0) (neg vert qx) (neg vert qt) (.ofNat r) fun h1 =>
    mkE vert al (Int.neg (.ofNat A2.m)) (Int.neg A2.h) (neg vert q0) (neg vert qx) (neg vert qt) (Int.neg (.ofNat r)) fun l1 =>
    chord C W mi mj (n + 2) h1 h1 l1 l1 A fun A => linesM C W mi mj vert A2 B2 al ral c w n A k

def quart (z : Int) : Int := match z with
  | .ofNat n => .ofNat (n / 4)
  | .negSucc n => .negSucc (n / 4)

/-- Small tilts, offset `u sin θ` near a grid line: the lines `-2, …, 2` (`i' = 1, …, 5`). -/
def linesN (C W mi mj : Nat) (vert : Bool) (A2 B2 K Cc : En) (hm hh : Nat) (al : Fm) (ral : Nat) (c : Int) (w : Nat) :
    Nat → Acc → (Acc → Bool) → Bool
  | 0, A, k => k A
  | n + 1, A, k =>
    prod K.m K.h K.d c w fun q0 qx qt r => force (r + A2.d + ral + B2.d + 2) fun r =>
    forceI (Int.sub (.ofNat n) 2) fun p =>
    forceI (neg (!vert) (quart (Int.mul (.ofNat B2.m) p))) fun bm =>
    forceI (neg (!vert) (quart (Int.mul B2.h p))) fun bh =>
    mkE vert al (Int.add (.ofNat A2.m) bm) (Int.add A2.h bh) (neg vert q0) (neg vert qx) (neg vert qt) (.ofNat r) fun h1 =>
    mkE vert al (Int.sub bm (.ofNat A2.m)) (Int.sub bh A2.h) (neg vert q0) (neg vert qx) (neg vert qt) (Int.neg (.ofNat r)) fun l1 =>
    prod Cc.m Cc.h Cc.d c w fun q0 qx qt r => force (r + ral) fun r =>
    match (cond vert (Nat.beq n 4) (Nat.beq n 0)) with
    | true => mkE vert al (.ofNat hm) (.ofNat hh) (neg (!vert) q0) (neg (!vert) qx) (neg (!vert) qt) (.ofNat r) fun h2 =>
        chord C W mi mj (n + 1) h1 h2 l1 l1 A fun A => linesN C W mi mj vert A2 B2 K Cc hm hh al ral c w n A k
    | false => match (cond vert (Nat.beq n 0) (Nat.beq n 4)) with
      | true => mkE vert al (Int.neg (.ofNat hm)) (Int.neg (.ofNat hh)) (neg (!vert) q0) (neg (!vert) qx) (neg (!vert) qt) (Int.neg (.ofNat r)) fun l2 =>
        chord C W mi mj (n + 1) h1 h1 l1 l2 A fun A => linesN C W mi mj vert A2 B2 K Cc hm hh al ral c w n A k
      | false => chord C W mi mj (n + 1) h1 h1 l1 l1 A fun A => linesN C W mi mj vert A2 B2 K Cc hm hh al ral c w n A k

/-! ### Areas -/

/-- `2 S C / D²` times the area of `{p ∈ v + cone : p.1 ≤ X, p.2 ≤ Y}`, cone spanned by `(C,S)` and `(-S,C)`. -/
def tip (C S D2 vx vy X Y : Nat) : Nat :=
  match Nat.ble Y vy with
  | true => 0
  | false => force (Y - vy) fun b => match Nat.ble vx X with
    | true => force (b * C - (X - vx) * S) fun g => b * b * D2 - g * g
    | false => force (b * S - (vx - X) * C) fun g => g * g

structure Rect where
  C : Nat
  S : Nat
  D2 : Nat
  x0 : Nat
  y0 : Nat
  x1 : Nat
  y1 : Nat
  x2 : Nat
  y2 : Nat
  x3 : Nat
  y3 : Nat

def quad (R : Rect) (X Y : Nat) : Nat :=
  (tip R.C R.S R.D2 R.x0 R.y0 X Y + tip R.C R.S R.D2 R.x3 R.y3 X Y) - (tip R.C R.S R.D2 R.x1 R.y1 X Y + tip R.C R.S R.D2 R.x2 R.y2 X Y)

/-- Values of `quad` at the grid points `(i, Y)`, `i = n, …, 7`. -/
def rowq (R : Rect) (st Y : Nat) : Nat → Nat → (List Nat → Bool) → Bool
  | 0, _, k => k []
  | f + 1, X, k => force (quad R X Y) fun v => rowq R st Y f (X + st) fun l => k (v :: l)

/-- One row of cells. `a, b`: values below and above for `Q⁺`; `a', b'`: for `Q⁻`. -/
def rowc (den : Nat) : List (Nat × Nat) → List Nat → List Nat → List Nat → List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | (P, M) :: r, a0 :: a1 :: a, b0 :: b1 :: b, c0 :: c1 :: c, d0 :: d1 :: d, p, n, k =>
    match (b1 + a0) - (a1 + b0) with
    | 0 => rowc den r (a1 :: a) (b1 :: b) (c1 :: c) (d1 :: d) p n k
    | u + 1 => force ((u + den) / den) fun q => force (((d1 + c0) - (c1 + d0)) / den) fun q' =>
      match Nat.ble q 2097152 && Nat.ble q' 2097152 with
      | true => force (p + P * q) fun p => force (n + M * q') fun n => rowc den r (a1 :: a) (b1 :: b) (c1 :: c) (d1 :: d) p n k
      | false => false
  | _, _, _, _, _, p, n, k => k p n

def cellsum (R R' : Rect) (den st Y0 : Nat) : List (List (Nat × Nat)) → Nat → List Nat → List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | [], _, _, _, p, n, k => k p n
  | row :: rs, Y, a, c, p, n, k => force (Y + st) fun Y =>
    rowq R st Y 8 Y0 fun b => rowq R' st Y 8 Y0 fun d =>
    rowc den row a b c d p n fun p n => cellsum R R' den st Y0 rs Y b d p n k

def rect (C S D2 : Nat) (xc yc hu hv : Nat) (k : Rect → Bool) : Bool :=
  force (xc + hv * S - hu * C) fun x0 => force (yc - (hu * S + hv * C)) fun y0 =>
  force (x0 + 2 * hu * C) fun x1 => force (y0 + 2 * hu * S) fun y1 =>
  force (x0 - 2 * hv * S) fun x2 => force (y0 + 2 * hv * C) fun y2 =>
  force (x1 - 2 * hv * S) fun x3 => force (y1 + 2 * hv * C) fun y3 => k ⟨C, S, D2, x0, y0, x1, y1, x2, y2, x3, y3⟩

/-- Centre `(xc, yc)`, `eu, ev` = change of the half sides, tilt `tm`. -/
def areas (T : Tab) (tm : Nat) (xc yc : Int) (ex ey dt : Nat) (p n : Nat) (k : Nat → Nat → Bool) : Bool :=
  force (1099511627776 - tm * tm) fun C => force (2097152 * tm) fun S => force (1099511627776 + tm * tm) fun D =>
  force (D * D) fun D2 =>
  force (dt + (C * ex + S * ey) / D + 4) fun eu => force (dt + (S * ex + C * ey) / D + 4) fun ev =>
  force (Int.add xc 67108864).toNat fun X0 => force (Int.add yc 67108864).toNat fun Y0 =>
  match Nat.ble 33554432 X0 && (Nat.ble 33554432 Y0 && (Nat.ble eu 8388608 && Nat.ble ev 8388608)) with
  | false => false
  | true =>
  force (X0 * D) fun X => force (Y0 * D) fun Y =>
  rect C S D2 X Y (8388608 + eu) (8388608 + ev) fun R => rect C S D2 X Y (8388608 - eu) (8388608 - ev) fun R' =>
  force (4194304 * D) fun st => force (13 * st) fun Y0 => force (2 * S * C * D2 * 16777216) fun den =>
  rowq R st Y0 8 Y0 fun a => rowq R' st Y0 8 Y0 fun c => cellsum R R' den st Y0 T.cells Y0 a c p n k

/-! ### The box -/

def final (T : Tab) (A : Acc) : Bool :=
  force (T.L + A.n0) fun a =>
  (fun t => t (A.px) (A.nx) && t (A.nx) (A.px)) fun x x' => (fun t => t (A.py) (A.ny) && t (A.ny) (A.py)) fun y y' =>
  (fun t => t (A.pt) (A.nt) && t (A.nt) (A.pt)) fun z z' =>
    Nat.beq (Nat.land (a + x' + y' + z' - (A.p0 + x + y + z)) T.G) T.G

def MJ : Nat := 40

def boxR (T : Tab) (x y w v ta tb : Nat) : Bool :=
  force ((ta + tb) / 2) fun tm =>
  force (1099511627776 + ta * ta) fun Da => force (1099511627776 + tb * tb) fun Db => force (1099511627776 + tm * tm) fun Dm =>
  force (1099511627776 - ta * ta) fun Ca => force (1099511627776 - tb * tb) fun Cb => force (1099511627776 - tm * tm) fun Cm =>
  enc (4 * Da / ta) (4 * Db / tb) (4 * Dm / tm) fun m h d => (fun A1 =>
  enc (8 * Ca / ta) (8 * Cb / tb) (8 * Cm / tm) fun m h d => (fun B1 =>
  enc (8388608 * Da / Ca) (8388608 * Db / Cb) (8388608 * Dm / Cm) fun m h d => (fun A2 =>
  enc (35184372088832 * ta / Ca) (35184372088832 * tb / Cb) (35184372088832 * tm / Cm) fun m h d => (fun B2 =>
  linesR T.CV T.WV MJ 1 true A1 A2 B1 B2 ⟨.ofNat y, 0, .ofNat v, 0⟩ 0 (.ofNat x) w 8 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ fun A =>
  linesR T.CH T.WH 1 MJ false A1 A2 B1 B2 ⟨.ofNat x, .ofNat w, 0, 0⟩ 0 (.ofNat y) v 8 A fun A =>
  areas T tm (.ofNat x) (.ofNat y) w v (8 * (tb - ta)) A.p0 A.n0 fun p n => final T { A with p0 := p, n0 := n })
  ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩

def crd (near isx : Bool) (Sn : En) (c w : Nat) (k : Fm → Nat → Bool) : Bool := match near with
  | false => match isx with
    | true => k ⟨.ofNat c, .ofNat w, 0, 0⟩ 0
    | false => k ⟨.ofNat c, 0, .ofNat w, 0⟩ 0
  | true => prod Sn.m Sn.h Sn.d (.ofNat c) w fun a x t r => match isx with
    | true => k ⟨a, x, 0, t⟩ r
    | false => k ⟨a, 0, x, t⟩ r

def lin1 (T : Tab) (vert near : Bool) (A2 B2 K Cc : En) (hm hh : Nat) (al : Fm) (ral : Nat) (c w : Nat) (A : Acc) (k : Acc → Bool) : Bool :=
  match vert with
  | true => match near with
    | true => linesN T.CV T.WV MJ 1 true A2 B2 K Cc hm hh al ral (.ofNat c) w 5 A k
    | false => linesM T.CV T.WV MJ 1 true A2 B2 al ral (.ofNat c) w 4 A k
  | false => match near with
    | true => linesN T.CH T.WH 1 MJ false A2 B2 K Cc hm hh al ral (.ofNat c) w 5 A k
    | false => linesM T.CH T.WH 1 MJ false A2 B2 al ral (.ofNat c) w 4 A k

/-- Box lies in the range that the near-line coordinates cover. -/
def vac (near : Bool) (sa c w : Nat) : Bool := match near with
  | true => false
  | false => Nat.ble (16 * (c + w)) (9 * sa) || Nat.ble (16 * (4194304 + w)) (9 * sa + 16 * c)

def boxS (T : Tab) (kx ky : Bool) (x y w v ta tb : Nat) : Bool :=
  force ((ta + tb) / 2) fun tm =>
  force (1099511627776 + ta * ta) fun Da => force (1099511627776 + tb * tb) fun Db => force (1099511627776 + tm * tm) fun Dm =>
  force (1099511627776 - ta * ta) fun Ca => force (1099511627776 - tb * tb) fun Cb => force (1099511627776 - tm * tm) fun Cm =>
  force (35184372088832 * ta / Da) fun sa =>
  match vac kx sa x w || vac ky sa y v with
  | true => true
  | false =>
  enc sa (35184372088832 * tb / Db) (35184372088832 * tm / Dm) fun m h d => (fun Sn =>
  enc (16777216 * Ca / Da) (16777216 * Cb / Db) (16777216 * Cm / Dm) fun m h d => (fun Cc =>
  enc (8388608 * Da / Ca) (8388608 * Db / Cb) (8388608 * Dm / Cm) fun m h d => (fun A2 =>
  enc (35184372088832 * ta / Ca) (35184372088832 * tb / Cb) (35184372088832 * tm / Cm) fun m h d => (fun B2 =>
  enc (73786976294838206464 * (ta * ta) / (Ca * Da)) (73786976294838206464 * (tb * tb) / (Cb * Db)) (73786976294838206464 * (tm * tm) / (Cm * Dm)) fun m h d => (fun K =>
  crd kx true Sn x w fun X rx => crd ky false Sn y v fun Y ry =>
  force (4 * (ta + tb)) fun hm => force (4 * (tb - ta)) fun hh =>
  lin1 T true kx A2 B2 K Cc hm hh Y ry x w ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ fun A =>
  lin1 T false ky A2 B2 K Cc hm hh X rx y v A fun A =>
  areas T tm X.a Y.a (X.S + rx) (Y.S + ry) (8 * (tb - ta)) A.p0 A.n0 fun p n => final T { A with p0 := p, n0 := n })
  ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩) ⟨m, h, d⟩

def even (n : Nat) : Bool := Nat.beq (n % 2) 0

/-- Reads a tree (base 4 digits, preorder) and tests the leaves; a cut needs an even half width. -/
def run (box : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, x, y, w, v, ta, tb, c, k =>
    force (c / 4) fun c' =>
    match c % 4 with
    | 0 => match box x y w v ta tb with
      | true => k c'
      | false => false
    | 1 => force ((ta + tb) / 2) fun m => match even (ta + tb) && even (ta + m) && even (m + tb) with
      | true => run box f x y w v ta m c' fun c => run box f x y w v m tb c k
      | false => false
    | 2 => force (w / 2) fun h => match even w with
      | true => run box f (x - h) y h v ta tb c' fun c => run box f (x + h) y h v ta tb c k
      | false => false
    | _ => force (v / 2) fun h => match even v with
      | true => run box f x (y - h) w h ta tb c' fun c => run box f x (y + h) w h ta tb c k
      | false => false

end SquareCover.Aff

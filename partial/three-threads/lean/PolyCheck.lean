/-
Verified arithmetic for nested polynomials with natural-number coefficients (core Lean 4.36.0, no Mathlib).
`P n` is the type of polynomials in n variables: a polynomial in n+1 variables is the list of its coefficients (lowest
degree first) in the last variable. `ev` evaluates (in Int), `comp` substitutes polynomials. A signed polynomial is a pair (positive part, negative part). 
Identities are certified by Kronecker substitution: `kron` says that two polynomials with natural coefficients are equal as
functions if their values at one rapidly growing point agree and simple size bounds hold. So the kernel only multiplies
big natural numbers (`decide +kernel`).
-/
namespace PolyCheck

@[reducible] def P : Nat → Type
  | 0 => Nat
  | n+1 => List (P n)

def addL {α} (f : α → α → α) : List α → List α → List α
  | [], b => b
  | a, [] => a
  | x::a, y::b => f x y :: addL f a b

def mulL {α} (z : α) (f g : α → α → α) : List α → List α → List α
  | [], _ => []
  | x::a, b => addL f (b.map (g x)) (z :: mulL z f g a b)

def zero : (n : Nat) → P n
  | 0 => (0 : Nat)
  | _+1 => []
def add : (n : Nat) → P n → P n → P n
  | 0 => Nat.add
  | n+1 => addL (add n)
def mul : (n : Nat) → P n → P n → P n
  | 0 => Nat.mul
  | n+1 => mulL (zero n) (add n) (mul n)
def con : (n : Nat) → Nat → P n
  | 0 => fun c => c
  | n+1 => fun c => [con n c]
/-- the variable with index `i` (0-based) -/
def var : (n i : Nat) → P n
  | 0, _ => (0 : Nat)
  | n+1, i => if i = n then [zero n, con n 1] else [var n i]

def evL {α} (e : α → Int) (x : Int) : List α → Int
  | [] => 0
  | a::l => e a + x * evL e x l
def ev : (n : Nat) → (Nat → Int) → P n → Int
  | 0, _ => fun c => ((c : Nat) : Int)
  | n+1, r => evL (ev n r) (r n)

theorem evL_add {α} (e : α → Int) (f : α → α → α) (h : ∀ a b, e (f a b) = e a + e b) (x : Int) :
    ∀ a b, evL e x (addL f a b) = evL e x a + evL e x b
  | [], b => by simp [addL, evL]
  | a::l, [] => by simp [addL, evL]
  | a::l, b::k => by simp only [addL, evL, h, evL_add e f h x l k]; grind

theorem evL_map {α} (e : α → Int) (g : α → α → α) (h : ∀ a b, e (g a b) = e a * e b) (x : Int) (a : α) :
    ∀ b, evL e x (b.map (g a)) = e a * evL e x b
  | [] => by simp [evL]
  | b::k => by simp only [List.map, evL, h, evL_map e g h x a k]; grind

theorem evL_mul {α} (e : α → Int) (z : α) (hz : e z = 0) (f g : α → α → α) (h : ∀ a b, e (f a b) = e a + e b)
    (h' : ∀ a b, e (g a b) = e a * e b) (x : Int) : ∀ a b, evL e x (mulL z f g a b) = evL e x a * evL e x b
  | [], b => by simp [mulL, evL]
  | a::l, b => by
      simp only [mulL, evL_add e f h, evL_map e g h', evL, hz, evL_mul e z hz f g h h' x l b]; grind

theorem ev_zero (r) : ∀ n, ev n r (zero n) = 0
  | 0 => rfl
  | _+1 => rfl
theorem ev_add (r) : ∀ n a b, ev n r (add n a b) = ev n r a + ev n r b
  | 0, a, b => Int.natCast_add a b
  | n+1, a, b => evL_add _ _ (ev_add r n) _ a b
theorem ev_mul (r) : ∀ n a b, ev n r (mul n a b) = ev n r a * ev n r b
  | 0, a, b => Int.natCast_mul a b
  | n+1, a, b => evL_mul _ _ (ev_zero r n) _ _ (ev_add r n) (ev_mul r n) _ a b
theorem ev_con (r) : ∀ n (c : Nat), ev n r (con n c) = (c : Int)
  | 0, _ => rfl
  | n+1, c => by simp [ev, con, evL, ev_con r n c]
theorem ev_var (r) : ∀ n i, i < n → ev n r (var n i) = r i
  | n+1, i, h => by
      unfold var; split
      · rename_i h'; subst h'; simp [ev, evL, ev_zero, ev_con]
      · simp only [ev, evL]; rw [ev_var r n i (by omega)]; simp

theorem ev_nonneg (r : Nat → Int) (hr : ∀ i, 0 ≤ r i) : ∀ n p, 0 ≤ ev n r p
  | 0, c => Int.natCast_nonneg c
  | n+1, l => by
      induction l with
      | nil => exact Int.le_refl 0
      | cons a l ih => exact Int.add_nonneg (ev_nonneg r hr n a) (Int.mul_nonneg (hr n) ih)

/-! ### Kronecker substitution -/
def vL {α} (e : α → Nat) (x : Nat) : List α → Nat
  | [] => 0
  | a::l => e a + x * vL e x l
/-- value at a point with natural coordinates -/
def vN : (n : Nat) → (Nat → Nat) → P n → Nat
  | 0, _ => fun c => c
  | n+1, r => vL (vN n r) (r n)
theorem vN_cast (r : Nat → Nat) : ∀ n p, ((vN n r p : Nat) : Int) = ev n (fun i => (r i : Int)) p
  | 0, _ => rfl
  | n+1, l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        show ((vN n r a + r n * vL (vN n r) (r n) l : Nat) : Int) = _
        have ih' : ((vL (vN n r) (r n) l : Nat) : Int) = evL (ev n fun i => (r i : Int)) (r n : Int) l := ih
        rw [Int.natCast_add, Int.natCast_mul, vN_cast r n a, ih']; rfl
/-- the point `r` with the variables of index `≥ j` set to 1 -/
def cut (r : Nat → Nat) (j : Nat) : Nat → Nat := fun i => if i < j then r i else 1
/-- size bounds: with the variables `≥ j` set to 1 the value is below `r j` -/
def Bd (n : Nat) (r : Nat → Nat) (f : P n) : Prop := ∀ j, j < n → vN n (cut r j) f < r j

theorem vN_congr : ∀ (n : Nat) (r r' : Nat → Nat), (∀ i, i < n → r i = r' i) → ∀ p, vN n r p = vN n r' p
  | 0, _, _, _, _ => rfl
  | n+1, r, r', h, p => by
      show vL _ _ p = vL _ _ p
      rw [h n (by omega)]
      have : vN n r = vN n r' := funext (vN_congr n r r' (fun i hi => h i (by omega)))
      rw [this]
theorem Bd_head {n r} {a : P n} {l : List (P n)} (h : Bd (n+1) r (a::l)) : Bd n r a ∧ vN n r a < r n := by
  constructor
  · intro j hj
    have := h j (by omega)
    have e : vN (n+1) (cut r j) (a::l) = vN n (cut r j) a + cut r j n * vL (vN n (cut r j)) (cut r j n) l := rfl
    omega
  · have := h n (by omega)
    have e : vN (n+1) (cut r n) (a::l) = vN n (cut r n) a + cut r n n * vL (vN n (cut r n)) (cut r n n) l := rfl
    have e2 : vN n (cut r n) a = vN n r a := vN_congr n _ _ (fun i hi => by simp [cut, hi]) a
    omega
theorem Bd_tail {n r} {a : P n} {l : List (P n)} (h : Bd (n+1) r (a::l)) : Bd (n+1) r l := by
  intro j hj
  have := h j hj
  have e : vN (n+1) (cut r j) (a::l) = vN n (cut r j) a + cut r j n * vN (n+1) (cut r j) l := rfl
  have c1 : cut r j n = 1 := by simp [cut]; omega
  rw [e, c1] at this; omega
theorem Bd_nil {n r} {f : P (n+1)} (h : Bd (n+1) r f) : Bd (n+1) r ([] : List (P n)) := by
  intro j hj; have := h j hj; show 0 < _; omega
theorem Bd_zero {n r} (h : ∀ j, j < n → 0 < r j) : Bd n r (zero n) := by
  intro j hj
  have : vN n (cut r j) (zero n) = 0 := by cases n <;> rfl
  rw [this]; exact h j hj

/-- division step -/
theorem split {R a b u v : Nat} (ha : a < R) (hb : b < R) (h : a + R*u = b + R*v) : a = b ∧ u = v := by
  have h1 := congrArg (· % R) h; have h2 := congrArg (· / R) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  have hR : 0 < R := by omega
  simp only [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at h2
  exact ⟨h1, by omega⟩

theorem kron (r : Nat → Nat) (hp : ∀ i, 0 < r i) (ρ : Nat → Int) :
    ∀ n (f g : P n), Bd n r f → Bd n r g → vN n r f = vN n r g → ev n ρ f = ev n ρ g
  | 0, f, g, _, _, h => congrArg (fun c : Nat => (c : Int)) h
  | n+1, f, g, hf, hg, h => by
      have z0 : vN n r (zero n) = 0 := by cases n <;> rfl
      have ez := ev_zero ρ n
      induction f generalizing g with
      | nil =>
        induction g with
        | nil => rfl
        | cons b k ih =>
          obtain ⟨b1, b2⟩ := Bd_head hg
          have h' : 0 + r n * 0 = vN n r b + r n * vN (n+1) r k := by rw [Nat.mul_zero]; exact h
          obtain ⟨e1, e2⟩ := split (hp n) b2 h'
          have i1 := kron r hp ρ n (zero n) b (Bd_zero fun j _ => hp j) b1 (by rw [z0]; exact e1)
          have i2 : ev (n+1) ρ [] = ev (n+1) ρ k := ih (Bd_tail hg) e2
          show (0:Int) = ev n ρ b + ρ n * ev (n+1) ρ k
          rw [← i1, ← i2, ez]; simp [ev, evL]
      | cons a l ih =>
        obtain ⟨a1, a2⟩ := Bd_head hf
        cases g with
        | nil =>
          have h' : vN n r a + r n * vN (n+1) r l = 0 + r n * 0 := by rw [Nat.mul_zero]; exact h
          obtain ⟨e1, e2⟩ := split a2 (hp n) h'
          have i1 := kron r hp ρ n a (zero n) a1 (Bd_zero fun j _ => hp j) (by rw [z0]; exact e1)
          have i2 : ev (n+1) ρ l = ev (n+1) ρ [] := ih [] (Bd_tail hf) hg e2
          show ev n ρ a + ρ n * ev (n+1) ρ l = (0:Int)
          rw [i1, i2, ez]; simp [ev, evL]
        | cons b k =>
          obtain ⟨b1, b2⟩ := Bd_head hg
          obtain ⟨e1, e2⟩ := split (u := vN (n+1) r l) (v := vN (n+1) r k) a2 b2 h
          have i1 := kron r hp ρ n a b a1 b1 e1
          have i2 := ih k (Bd_tail hf) (Bd_tail hg) e2
          show ev n ρ a + ρ n * ev (n+1) ρ l = ev n ρ b + ρ n * ev (n+1) ρ k
          rw [i1, i2]

/-! ### Expressions in five variables -/
abbrev S := P 4 × P 4
/-- order of the variables of a literal: innermost list l4, then l3, l2, outermost l1 -/
def rho (a b c d : Int) : Nat → Int := fun i => match i with | 0 => d | 1 => c | 2 => b | _ => a
/-- value of a signed polynomial literal (positive part, negative part) -/
def pe (p : S) (a b c d : Int) : Int := ev 4 (rho a b c d) p.1 - ev 4 (rho a b c d) p.2

inductive E where
  | c (a : Nat) | v (i : Fin 5) | add (a b : E) | mul (a b : E) | sub (a b : E) | app (p : S) (a b c d : E)
def E.eval (r : Nat → Int) : E → Int
  | .c a => a | .v i => r i
  | .add a b => a.eval r + b.eval r | .mul a b => a.eval r * b.eval r | .sub a b => a.eval r - b.eval r
  | .app p a b a' b' => pe p (a.eval r) (b.eval r) (a'.eval r) (b'.eval r)

abbrev Pr := Nat × Nat
def Pr.add (a b : Pr) : Pr := (a.1 + b.1, a.2 + b.2)
def Pr.mul (a b : Pr) : Pr := (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)
def hL {α} (e : α → Pr) (x : Pr) : List α → Pr
  | [] => (0, 0)
  | a::l => Pr.add (e a) (Pr.mul x (hL e x l))
def hN : (n : Nat) → (Nat → Pr) → P n → Pr
  | 0, _ => fun c => (c, 0)
  | n+1, s => hL (hN n s) (s n)
def s4 (a b c d : Pr) : Nat → Pr := fun i => match i with | 0 => d | 1 => c | 2 => b | _ => a
/-- (positive, negative) value at a natural point -/
def E.val (r : Nat → Nat) : E → Pr
  | .c a => (a, 0) | .v i => (r i, 0)
  | .add a b => Pr.add (a.val r) (b.val r) | .mul a b => Pr.mul (a.val r) (b.val r)
  | .sub a b => Pr.add (a.val r) ((b.val r).2, (b.val r).1)
  | .app p a b a' b' =>
      let s := s4 (a.val r) (b.val r) (a'.val r) (b'.val r)
      Pr.add (hN 4 s p.1) ((hN 4 s p.2).2, (hN 4 s p.2).1)

/-- `x` is represented by a pair of polynomials with natural coefficients -/
def Rep (x : (Nat → Int) → Int) (v : (Nat → Nat) → Pr) : Prop :=
  ∃ f g : P 5, (∀ ρ, x ρ = ev 5 ρ f - ev 5 ρ g) ∧ ∀ r, v r = (vN 5 r f, vN 5 r g)
theorem vN_add (r a b) : vN 5 r (add 5 a b) = vN 5 r a + vN 5 r b := by
  apply Int.ofNat.inj; show ((_ : Nat) : Int) = ((_ : Nat) : Int)
  rw [Int.natCast_add]; simp only [vN_cast, ev_add]
theorem vN_mul (r a b) : vN 5 r (mul 5 a b) = vN 5 r a * vN 5 r b := by
  apply Int.ofNat.inj; show ((_ : Nat) : Int) = ((_ : Nat) : Int)
  rw [Int.natCast_mul]; simp only [vN_cast, ev_mul]
theorem vN_con (r a) : vN 5 r (con 5 a) = a := by
  apply Int.ofNat.inj; show ((_ : Nat) : Int) = ((_ : Nat) : Int)
  simp only [vN_cast, ev_con]
theorem vN_var (r i) (h : i < 5) : vN 5 r (var 5 i) = r i := by
  apply Int.ofNat.inj; show ((_ : Nat) : Int) = ((_ : Nat) : Int)
  simp only [vN_cast, ev_var _ 5 i h]
theorem Rep.con (a : Nat) : Rep (fun _ => a) (fun _ => (a, 0)) :=
  ⟨PolyCheck.con 5 a, zero 5, fun ρ => by rw [ev_con, ev_zero]; simp, fun r => by rw [vN_con]; rfl⟩
theorem Rep.add {x y v w} (h : Rep x v) (k : Rep y w) : Rep (fun ρ => x ρ + y ρ) (fun r => Pr.add (v r) (w r)) := by
  obtain ⟨f, g, h1, h2⟩ := h; obtain ⟨f', g', k1, k2⟩ := k
  exact ⟨PolyCheck.add 5 f f', PolyCheck.add 5 g g', fun ρ => by simp only [h1, k1, ev_add]; omega,
    fun r => by simp only [h2, k2, Pr.add, vN_add]⟩
theorem Rep.neg {x v} (h : Rep x v) : Rep (fun ρ => - x ρ) (fun r => ((v r).2, (v r).1)) := by
  obtain ⟨f, g, h1, h2⟩ := h
  exact ⟨g, f, fun ρ => by simp only [h1]; omega, fun r => by simp only [h2]⟩
theorem Rep.mul {x y v w} (h : Rep x v) (k : Rep y w) : Rep (fun ρ => x ρ * y ρ) (fun r => Pr.mul (v r) (w r)) := by
  obtain ⟨f, g, h1, h2⟩ := h; obtain ⟨f', g', k1, k2⟩ := k
  exact ⟨PolyCheck.add 5 (PolyCheck.mul 5 f f') (PolyCheck.mul 5 g g'), PolyCheck.add 5 (PolyCheck.mul 5 f g') (PolyCheck.mul 5 g f'),
    fun ρ => by simp only [h1, k1, ev_add, ev_mul]; grind, fun r => by simp only [h2, k2, Pr.mul, vN_add, vN_mul]⟩
theorem Rep.congr {x y v} (h : Rep x v) (e : ∀ ρ, x ρ = y ρ) : Rep y v := by
  have : x = y := funext e
  exact this ▸ h
theorem Rep.horner (x : Nat → (Nat → Int) → Int) (v : Nat → (Nat → Nat) → Pr) (h : ∀ i, Rep (x i) (v i)) :
    ∀ n p, Rep (fun ρ => ev n (fun i => x i ρ) p) (fun r => hN n (fun i => v i r) p)
  | 0, c => Rep.con c
  | n+1, l => by
      induction l with
      | nil => exact Rep.con 0
      | cons a l ih => exact Rep.add (Rep.horner x v h n a) (Rep.mul (h n) ih)
theorem E.rep : ∀ e : E, Rep (fun ρ => e.eval ρ) (fun r => e.val r)
  | .c a => Rep.con a
  | .v i => ⟨var 5 i, zero 5, fun ρ => by rw [ev_var _ 5 i i.2, ev_zero]; simp [E.eval], fun r => by rw [vN_var _ i i.2]; rfl⟩
  | .add a b => Rep.add a.rep b.rep
  | .mul a b => Rep.mul a.rep b.rep
  | .sub a b => (Rep.add a.rep (Rep.neg b.rep)).congr fun ρ => by simp only [E.eval]; omega
  | .app p a b a' b' => by
      have h : ∀ i, Rep (fun ρ => rho (a.eval ρ) (b.eval ρ) (a'.eval ρ) (b'.eval ρ) i) (fun r => s4 (a.val r) (b.val r) (a'.val r) (b'.val r) i) := by
        intro i; match i with
        | 0 => exact b'.rep
        | 1 => exact a'.rep
        | 2 => exact b.rep
        | n+3 => exact a.rep
      have h1 := Rep.horner _ _ h 4 p.1
      have h2 := Rep.neg (Rep.horner _ _ h 4 p.2)
      exact (Rep.add h1 h2).congr fun ρ => Int.sub_eq_add_neg.symm

def pt (r0 r1 r2 r3 r4 : Nat) : Nat → Nat := fun i => match i with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4
/-- total of the four parts at a point -/
def tot (a b : E) (r : Nat → Nat) : Nat := (a.val r).1 + (b.val r).2 + ((a.val r).2 + (b.val r).1)
/-- the check done by the kernel -/
def chk (a b : E) (r0 r1 r2 r3 r4 : Nat) : Bool :=
  Nat.blt 0 r4 && Nat.blt (tot a b (pt 1 1 1 1 1)) r0 && Nat.blt (tot a b (pt r0 1 1 1 1)) r1 && Nat.blt (tot a b (pt r0 r1 1 1 1)) r2
  && Nat.blt (tot a b (pt r0 r1 r2 1 1)) r3 && Nat.blt (tot a b (pt r0 r1 r2 r3 1)) r4
  && Nat.beq ((a.val (pt r0 r1 r2 r3 r4)).1 + (b.val (pt r0 r1 r2 r3 r4)).2) ((a.val (pt r0 r1 r2 r3 r4)).2 + (b.val (pt r0 r1 r2 r3 r4)).1)
theorem chk_sound (a b : E) (r0 r1 r2 r3 r4 : Nat) (h : chk a b r0 r1 r2 r3 r4 = true) (ρ) : a.eval ρ = b.eval ρ := by
  obtain ⟨f, g, a1, a2⟩ := a.rep; obtain ⟨f', g', b1, b2⟩ := b.rep
  simp only [chk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨p4, q0⟩, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩ := h
  have lt : ∀ {x y : Nat}, Nat.blt x y = true → x < y := fun h => Nat.le_of_ble_eq_true h
  replace p4 := lt p4; replace q0 := lt q0; replace q1 := lt q1; replace q2 := lt q2; replace q3 := lt q3; replace q4 := lt q4
  replace q5 := Nat.eq_of_beq_eq_true q5
  have hp : ∀ i, 0 < pt r0 r1 r2 r3 r4 i := by
    intro i; match i with
    | 0 => show 0 < r0; omega
    | 1 => show 0 < r1; omega
    | 2 => show 0 < r2; omega
    | 3 => show 0 < r3; omega
    | n+4 => exact p4
  have key : ∀ (r : Nat → Nat), tot a b r = vN 5 r (add 5 f g') + vN 5 r (add 5 g f') := by
    intro r; simp only [tot]; have ha := a2 r; have hb := b2 r; simp only at ha hb; rw [ha, hb, vN_add, vN_add]
  have ce : ∀ j, j < 5 → ∀ p, vN 5 (cut (pt r0 r1 r2 r3 r4) j) p = vN 5 (match j with | 0 => pt 1 1 1 1 1 | 1 => pt r0 1 1 1 1 | 2 => pt r0 r1 1 1 1 | 3 => pt r0 r1 r2 1 1 | _ => pt r0 r1 r2 r3 1) p := by
    intro j hj p; apply vN_congr; intro i hi
    match j, hj, i, hi with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ => rfl
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ => rfl
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ => rfl
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ => rfl
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ => rfl
  have bd : ∀ p, (∀ r, vN 5 r p ≤ tot a b r) → Bd 5 (pt r0 r1 r2 r3 r4) p := by
    intro p hle j hj; rw [ce j hj]
    match j, hj with
    | 0, _ => exact Nat.lt_of_le_of_lt (hle _) q0
    | 1, _ => exact Nat.lt_of_le_of_lt (hle _) q1
    | 2, _ => exact Nat.lt_of_le_of_lt (hle _) q2
    | 3, _ => exact Nat.lt_of_le_of_lt (hle _) q3
    | 4, _ => exact Nat.lt_of_le_of_lt (hle _) q4
  have := kron _ hp ρ 5 (add 5 f g') (add 5 g f') (bd _ fun r => by rw [key]; omega) (bd _ fun r => by rw [key]; omega) (by
    have ha := a2 (pt r0 r1 r2 r3 r4); have hb := b2 (pt r0 r1 r2 r3 r4); simp only at ha hb
    rw [ha, hb] at q5; rw [vN_add, vN_add]; exact q5)
  rw [ev_add, ev_add] at this
  have ha := a1 ρ; have hb := b1 ρ; simp only at ha hb; omega

theorem pe_pos_nonneg (p : P 4) (x y z w : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) : 0 ≤ pe (p, []) x y z w := by
  have := ev_nonneg (rho x y z w) (by intro i; unfold rho; split <;> assumption) 4 p
  show 0 ≤ ev 4 _ p - 0; omega
end PolyCheck

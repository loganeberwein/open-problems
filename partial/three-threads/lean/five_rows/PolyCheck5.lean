import PolyCheck
/-
Checker for the five-row cells. A cell is a family of shapes l1..l5 given by polynomials in x0..x3 (linear forms), with
data D, forced factors, and terms (numerator, list of factors); a factor (a, b) stands for a + b*m.
`Cell5.sound`: if `ok` holds then for all integers x0..x3 >= 0 and all m, D > 0, every numerator is >= 0, and
   D * G5 l1..l5 m = (product of forced factors) * sum (numerator * product of factors).
Core Lean 4.36.0, no Mathlib.
-/
namespace PolyCheck

/-- entry (i,j) of the determinant: prod_(s<j) (m+i-s) * prod_(s>j) (l-i+s) -/
def en (l m : Int) (i : Int) : Nat → Int
  | 1 => (l-i+2)*(l-i+3)*(l-i+4)*(l-i+5)
  | 2 => (m+i-1)*(l-i+3)*(l-i+4)*(l-i+5)
  | 3 => (m+i-1)*(m+i-2)*(l-i+4)*(l-i+5)
  | 4 => (m+i-1)*(m+i-2)*(m+i-3)*(l-i+5)
  | _ => (m+i-1)*(m+i-2)*(m+i-3)*(m+i-4)
/-- the 5x5 determinant of the paper -/
def G5 (a b c d e m : Int) : Int :=
  (en a m 1 1*(en b m 2 2*(en c m 3 3*(en d m 4 4*en e m 5 5 - en d m 4 5*en e m 5 4) - en c m 3 4*(en d m 4 3*en e m 5 5 - en d m 4 5*en e m 5 3) + en c m 3 5*(en d m 4 3*en e m 5 4 - en d m 4 4*en e m 5 3)) - en b m 2 3*(en c m 3 2*(en d m 4 4*en e m 5 5 - en d m 4 5*en e m 5 4) - en c m 3 4*(en d m 4 2*en e m 5 5 - en d m 4 5*en e m 5 2) + en c m 3 5*(en d m 4 2*en e m 5 4 - en d m 4 4*en e m 5 2)) + en b m 2 4*(en c m 3 2*(en d m 4 3*en e m 5 5 - en d m 4 5*en e m 5 3) - en c m 3 3*(en d m 4 2*en e m 5 5 - en d m 4 5*en e m 5 2) + en c m 3 5*(en d m 4 2*en e m 5 3 - en d m 4 3*en e m 5 2)) - en b m 2 5*(en c m 3 2*(en d m 4 3*en e m 5 4 - en d m 4 4*en e m 5 3) - en c m 3 3*(en d m 4 2*en e m 5 4 - en d m 4 4*en e m 5 2) + en c m 3 4*(en d m 4 2*en e m 5 3 - en d m 4 3*en e m 5 2))) - en a m 1 2*(en b m 2 1*(en c m 3 3*(en d m 4 4*en e m 5 5 - en d m 4 5*en e m 5 4) - en c m 3 4*(en d m 4 3*en e m 5 5 - en d m 4 5*en e m 5 3) + en c m 3 5*(en d m 4 3*en e m 5 4 - en d m 4 4*en e m 5 3)) - en b m 2 3*(en c m 3 1*(en d m 4 4*en e m 5 5 - en d m 4 5*en e m 5 4) - en c m 3 4*(en d m 4 1*en e m 5 5 - en d m 4 5*en e m 5 1) + en c m 3 5*(en d m 4 1*en e m 5 4 - en d m 4 4*en e m 5 1)) + en b m 2 4*(en c m 3 1*(en d m 4 3*en e m 5 5 - en d m 4 5*en e m 5 3) - en c m 3 3*(en d m 4 1*en e m 5 5 - en d m 4 5*en e m 5 1) + en c m 3 5*(en d m 4 1*en e m 5 3 - en d m 4 3*en e m 5 1)) - en b m 2 5*(en c m 3 1*(en d m 4 3*en e m 5 4 - en d m 4 4*en e m 5 3) - en c m 3 3*(en d m 4 1*en e m 5 4 - en d m 4 4*en e m 5 1) + en c m 3 4*(en d m 4 1*en e m 5 3 - en d m 4 3*en e m 5 1))) + en a m 1 3*(en b m 2 1*(en c m 3 2*(en d m 4 4*en e m 5 5 - en d m 4 5*en e m 5 4) - en c m 3 4*(en d m 4 2*en e m 5 5 - en d m 4 5*en e m 5 2) + en c m 3 5*(en d m 4 2*en e m 5 4 - en d m 4 4*en e m 5 2)) - en b m 2 2*(en c m 3 1*(en d m 4 4*en e m 5 5 - en d m 4 5*en e m 5 4) - en c m 3 4*(en d m 4 1*en e m 5 5 - en d m 4 5*en e m 5 1) + en c m 3 5*(en d m 4 1*en e m 5 4 - en d m 4 4*en e m 5 1)) + en b m 2 4*(en c m 3 1*(en d m 4 2*en e m 5 5 - en d m 4 5*en e m 5 2) - en c m 3 2*(en d m 4 1*en e m 5 5 - en d m 4 5*en e m 5 1) + en c m 3 5*(en d m 4 1*en e m 5 2 - en d m 4 2*en e m 5 1)) - en b m 2 5*(en c m 3 1*(en d m 4 2*en e m 5 4 - en d m 4 4*en e m 5 2) - en c m 3 2*(en d m 4 1*en e m 5 4 - en d m 4 4*en e m 5 1) + en c m 3 4*(en d m 4 1*en e m 5 2 - en d m 4 2*en e m 5 1))) - en a m 1 4*(en b m 2 1*(en c m 3 2*(en d m 4 3*en e m 5 5 - en d m 4 5*en e m 5 3) - en c m 3 3*(en d m 4 2*en e m 5 5 - en d m 4 5*en e m 5 2) + en c m 3 5*(en d m 4 2*en e m 5 3 - en d m 4 3*en e m 5 2)) - en b m 2 2*(en c m 3 1*(en d m 4 3*en e m 5 5 - en d m 4 5*en e m 5 3) - en c m 3 3*(en d m 4 1*en e m 5 5 - en d m 4 5*en e m 5 1) + en c m 3 5*(en d m 4 1*en e m 5 3 - en d m 4 3*en e m 5 1)) + en b m 2 3*(en c m 3 1*(en d m 4 2*en e m 5 5 - en d m 4 5*en e m 5 2) - en c m 3 2*(en d m 4 1*en e m 5 5 - en d m 4 5*en e m 5 1) + en c m 3 5*(en d m 4 1*en e m 5 2 - en d m 4 2*en e m 5 1)) - en b m 2 5*(en c m 3 1*(en d m 4 2*en e m 5 3 - en d m 4 3*en e m 5 2) - en c m 3 2*(en d m 4 1*en e m 5 3 - en d m 4 3*en e m 5 1) + en c m 3 3*(en d m 4 1*en e m 5 2 - en d m 4 2*en e m 5 1))) + en a m 1 5*(en b m 2 1*(en c m 3 2*(en d m 4 3*en e m 5 4 - en d m 4 4*en e m 5 3) - en c m 3 3*(en d m 4 2*en e m 5 4 - en d m 4 4*en e m 5 2) + en c m 3 4*(en d m 4 2*en e m 5 3 - en d m 4 3*en e m 5 2)) - en b m 2 2*(en c m 3 1*(en d m 4 3*en e m 5 4 - en d m 4 4*en e m 5 3) - en c m 3 3*(en d m 4 1*en e m 5 4 - en d m 4 4*en e m 5 1) + en c m 3 4*(en d m 4 1*en e m 5 3 - en d m 4 3*en e m 5 1)) + en b m 2 3*(en c m 3 1*(en d m 4 2*en e m 5 4 - en d m 4 4*en e m 5 2) - en c m 3 2*(en d m 4 1*en e m 5 4 - en d m 4 4*en e m 5 1) + en c m 3 4*(en d m 4 1*en e m 5 2 - en d m 4 2*en e m 5 1)) - en b m 2 4*(en c m 3 1*(en d m 4 2*en e m 5 3 - en d m 4 3*en e m 5 2) - en c m 3 2*(en d m 4 1*en e m 5 3 - en d m 4 3*en e m 5 1) + en c m 3 3*(en d m 4 1*en e m 5 2 - en d m 4 2*en e m 5 1))))
def enE (l m : E) (i : Nat) (j : Nat) : E :=
  let u := fun s : Nat => E.sub (.add m (.c i)) (.c s)
  let v := fun s : Nat => E.add (.sub l (.c i)) (.c s)
  match j with
  | 1 => .mul (.mul (.mul (v 2) (v 3)) (v 4)) (v 5)
  | 2 => .mul (.mul (.mul (u 1) (v 3)) (v 4)) (v 5)
  | 3 => .mul (.mul (.mul (u 1) (u 2)) (v 4)) (v 5)
  | 4 => .mul (.mul (.mul (u 1) (u 2)) (u 3)) (v 5)
  | _ => .mul (.mul (.mul (u 1) (u 2)) (u 3)) (u 4)
def G5E (a b c d e m : E) : E :=
  (.add (.sub (.add (.sub (.mul (enE a m 1 1) (.sub (.add (.sub (.mul (enE b m 2 2) (.add (.sub (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 4) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 4)))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 3) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 3))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 3) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 3)))))) (.mul (enE b m 2 3) (.add (.sub (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 4) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 4)))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 2) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 2))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 2) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 2))))))) (.mul (enE b m 2 4) (.add (.sub (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 3) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 2) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 2))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 2) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 2))))))) (.mul (enE b m 2 5) (.add (.sub (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 3) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 2) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 2))))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 2) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 2)))))))) (.mul (enE a m 1 2) (.sub (.add (.sub (.mul (enE b m 2 1) (.add (.sub (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 4) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 4)))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 3) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 3))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 3) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 3)))))) (.mul (enE b m 2 3) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 4) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 4)))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 1) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 1))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 1) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 1))))))) (.mul (enE b m 2 4) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 3) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 1) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 1))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 1) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 1))))))) (.mul (enE b m 2 5) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 3) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 1) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 1))))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 1) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 1))))))))) (.mul (enE a m 1 3) (.sub (.add (.sub (.mul (enE b m 2 1) (.add (.sub (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 4) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 4)))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 2) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 2))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 2) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 2)))))) (.mul (enE b m 2 2) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 4) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 4)))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 1) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 1))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 1) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 1))))))) (.mul (enE b m 2 4) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 2) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 2)))) (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 1) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 1))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 1) (enE e m 5 2)) (.mul (enE d m 4 2) (enE e m 5 1))))))) (.mul (enE b m 2 5) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 2) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 2)))) (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 1) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 1))))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 1) (enE e m 5 2)) (.mul (enE d m 4 2) (enE e m 5 1))))))))) (.mul (enE a m 1 4) (.sub (.add (.sub (.mul (enE b m 2 1) (.add (.sub (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 3) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 2) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 2))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 2) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 2)))))) (.mul (enE b m 2 2) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 3) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 1) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 1))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 1) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 1))))))) (.mul (enE b m 2 3) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 2) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 2)))) (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 1) (enE e m 5 5)) (.mul (enE d m 4 5) (enE e m 5 1))))) (.mul (enE c m 3 5) (.sub (.mul (enE d m 4 1) (enE e m 5 2)) (.mul (enE d m 4 2) (enE e m 5 1))))))) (.mul (enE b m 2 5) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 2) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 2)))) (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 1) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 1))))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 1) (enE e m 5 2)) (.mul (enE d m 4 2) (enE e m 5 1))))))))) (.mul (enE a m 1 5) (.sub (.add (.sub (.mul (enE b m 2 1) (.add (.sub (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 3) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 2) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 2))))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 2) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 2)))))) (.mul (enE b m 2 2) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 3) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 3)))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 1) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 1))))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 1) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 1))))))) (.mul (enE b m 2 3) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 2) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 2)))) (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 1) (enE e m 5 4)) (.mul (enE d m 4 4) (enE e m 5 1))))) (.mul (enE c m 3 4) (.sub (.mul (enE d m 4 1) (enE e m 5 2)) (.mul (enE d m 4 2) (enE e m 5 1))))))) (.mul (enE b m 2 4) (.add (.sub (.mul (enE c m 3 1) (.sub (.mul (enE d m 4 2) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 2)))) (.mul (enE c m 3 2) (.sub (.mul (enE d m 4 1) (enE e m 5 3)) (.mul (enE d m 4 3) (enE e m 5 1))))) (.mul (enE c m 3 3) (.sub (.mul (enE d m 4 1) (enE e m 5 2)) (.mul (enE d m 4 2) (enE e m 5 1)))))))))
theorem G5E_eval (a b c d e m : E) (r) : (G5E a b c d e m).eval r = G5 (a.eval r) (b.eval r) (c.eval r) (d.eval r) (e.eval r) (m.eval r) := by
  simp only [G5E, G5, enE, en, E.eval]; rfl

structure Cell5 where
  l : S × S × S × S × S
  D : S
  forced : List (S × S)
  terms : List (S × List (S × S))
def ap (p : S) : E := .app p (.v 3) (.v 2) (.v 1) (.v 0)
/-- value of a literal at (x0,x1,x2,x3) -/
def at4 (p : S) (r : Nat → Int) : Int := pe p (r 3) (r 2) (r 1) (r 0)
def facE : List (S × S) → E
  | [] => .c 1
  | f :: t => .mul (.add (ap f.1) (.mul (ap f.2) (.v 4))) (facE t)
def fac (r : Nat → Int) : List (S × S) → Int
  | [] => 1
  | f :: t => (at4 f.1 r + at4 f.2 r * r 4) * fac r t
def sumE : List (S × List (S × S)) → E
  | [] => .c 0
  | t :: k => .add (.mul (ap t.1) (facE t.2)) (sumE k)
def sum (r : Nat → Int) : List (S × List (S × S)) → Int
  | [] => 0
  | t :: k => at4 t.1 r * fac r t.2 + sum r k
theorem facE_eval (r) : ∀ l, (facE l).eval r = fac r l
  | [] => rfl
  | f :: t => by simp only [facE, fac, E.eval, facE_eval r t, ap, at4]; rfl
theorem sumE_eval (r) : ∀ l, (sumE l).eval r = sum r l
  | [] => rfl
  | t :: k => by simp only [sumE, sum, E.eval, sumE_eval r k, facE_eval, ap, at4]; rfl
def isNil {α} : List α → Bool | [] => true | _ => false
/-- constant coefficient -/
def cst : (n : Nat) → P n → Nat
  | 0 => fun c => c
  | n+1 => fun l => match l with | [] => 0 | a :: _ => cst n a
theorem cst_le (r : Nat → Int) (hr : ∀ i, 0 ≤ r i) : ∀ n p, (cst n p : Int) ≤ ev n r p
  | 0, _ => Int.le_refl _
  | n+1, [] => Int.le_refl 0
  | n+1, a :: l => by
      have h1 := cst_le r hr n a
      have h2 : 0 ≤ r n * evL (ev n r) (r n) l := Int.mul_nonneg (hr n) (ev_nonneg r hr (n+1) l)
      show (cst n a : Int) ≤ ev n r a + r n * evL (ev n r) (r n) l
      omega
def Cell5.lhs (c : Cell5) : E := .mul (ap c.D) (G5E (ap c.l.1) (ap c.l.2.1) (ap c.l.2.2.1) (ap c.l.2.2.2.1) (ap c.l.2.2.2.2) (.v 4))
def Cell5.rhs (c : Cell5) : E := .mul (facE c.forced) (sumE c.terms)
def Cell5.ok (c : Cell5) (r0 r1 r2 r3 r4 : Nat) : Bool :=
  chk c.lhs c.rhs r0 r1 r2 r3 r4 && (isNil c.D.2 && Nat.ble 1 (cst 4 c.D.1)) && c.terms.all fun t => isNil t.1.2
theorem isNil_eq {α} : ∀ {l : List α}, isNil l = true → l = []
  | [], _ => rfl
theorem rho_nn {r : Nat → Int} (h : ∀ i, 0 ≤ r i) : ∀ i, 0 ≤ rho (r 3) (r 2) (r 1) (r 0) i := by
  intro i; unfold rho; split <;> exact h _
theorem at4_nn {p : S} {r : Nat → Int} (h : ∀ i, 0 ≤ r i) (hp : isNil p.2 = true) : 0 ≤ at4 p r := by
  obtain ⟨a, b⟩ := p; obtain rfl := isNil_eq hp
  exact pe_pos_nonneg a _ _ _ _ (h 3) (h 2) (h 1) (h 0)
theorem Cell5.sound (c : Cell5) {r0 r1 r2 r3 r4 : Nat} (h : c.ok r0 r1 r2 r3 r4 = true) (r : Nat → Int) :
    at4 c.D r * G5 (at4 c.l.1 r) (at4 c.l.2.1 r) (at4 c.l.2.2.1 r) (at4 c.l.2.2.2.1 r) (at4 c.l.2.2.2.2 r) (r 4) = fac r c.forced * sum r c.terms
    ∧ ((∀ i, 0 ≤ r i) → 0 < at4 c.D r ∧ ∀ t ∈ c.terms, 0 ≤ at4 t.1 r) := by
  simp only [Cell5.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  constructor
  · have e := chk_sound _ _ _ _ _ _ _ h1 r
    simp only [Cell5.lhs, Cell5.rhs, E.eval, G5E_eval, facE_eval, sumE_eval] at e
    exact e
  · intro hr
    refine ⟨?_, fun t ht => at4_nn hr (h4 t ht)⟩
    have k := cst_le _ (rho_nn hr) 4 c.D.1
    have k3 : 1 ≤ cst 4 c.D.1 := Nat.le_of_ble_eq_true h3
    have e2 : c.D.2 = [] := isNil_eq h2
    show 0 < ev 4 _ c.D.1 - ev 4 _ c.D.2
    rw [e2]; show 0 < ev 4 _ c.D.1 - 0; omega
end PolyCheck

/-
Three-row natural descents: the algebraic core, checked by core Lean 4.36.0 (no Mathlib).
l1 >= l2 >= l3 are the row lengths. `G` is the 3x3 determinant left after pulling the factors
(m+i)(m+i+1)...(m+l_i) out of det C(l_i+m, m+i-j). `C0..C3` are the coefficients c0..c3 times l1^2*l2*(l1-1).
-/
namespace ThreeRow

def G (l1 l2 l3 m : Int) : Int :=
  ((l1-1+2)*(l1-1+3))*(((m+2-1)*(l2-2+3))*((m+3-1)*(m+3-2)) - ((m+2-1)*(m+2-2))*((m+3-1)*(l3-3+3)))
  - ((m+1-1)*(l1-1+3))*(((l2-2+2)*(l2-2+3))*((m+3-1)*(m+3-2)) - ((m+2-1)*(m+2-2))*((l3-3+2)*(l3-3+3)))
  + ((m+1-1)*(m+1-2))*(((l2-2+2)*(l2-2+3))*((m+3-1)*(l3-3+3)) - ((m+2-1)*(l2-2+3))*((l3-3+2)*(l3-3+3)))

def C0 (l1 l2 l3 : Int) : Int := l1^5*l2^2 - l1^5*l2*l3 + l1^5*l2 - l1^4*l2^3 + l1^4*l2^2 + l1^4*l2*l3^2 - 4*l1^4*l2*l3 + 2*l1^4*l2 + l1^3*l2^3*l3 - 2*l1^3*l2^3 - l1^3*l2^2*l3^2 + 2*l1^3*l2^2*l3 - 3*l1^3*l2^2 + 3*l1^3*l2*l3^2 - 4*l1^3*l2*l3 - l1^3*l2 + 2*l1^2*l2^3*l3 + l1^2*l2^3 - 3*l1^2*l2^2*l3^2 + 5*l1^2*l2^2*l3 - l1^2*l2^2 + 2*l1^2*l2*l3^2 + l1^2*l2*l3 - 2*l1^2*l2 - l1*l2^3*l3 + 2*l1*l2^3 - 2*l1*l2^2*l3^2 + l1*l2^2*l3 + 2*l1*l2^2 + 2*l1*l2*l3 - 2*l2^3*l3 - 2*l2^2*l3

def C1 (l1 l2 l3 : Int) : Int := l1^4*l2*l3 - l1^4*l3 + l1^3*l2^3 - 3*l1^3*l2*l3^2 + 5*l1^3*l2*l3 - l1^3*l2 - l1^3*l3^2 - l1^3*l3 - 3*l1^2*l2^3*l3 + l1^2*l2^3 + 4*l1^2*l2^2*l3^2 - 6*l1^2*l2^2*l3 - l1^2*l2*l3^2 + 3*l1^2*l2*l3 - l1^2*l2 + l1^2*l3^2 + 2*l1^2*l3 + l1*l2^3*l3 - 2*l1*l2^3 + 2*l1*l2^2*l3^2 - 2*l1*l2*l3^2 - l1*l2*l3 + 2*l1*l2 + 2*l2^3*l3 - 2*l2*l3

def C2 (l1 l2 l3 : Int) : Int := l1^4*l3 + l1^3*l2^2 + l1^3*l2 + l1^3*l3^2 + l1^3*l3 - l1^2*l2^2*l3 - l1^2*l2^2 - 2*l1^2*l2*l3^2 - l1^2*l2*l3 - l1^2*l2 - l1^2*l3^2 - 2*l1^2*l3 - l1*l2^2*l3 + 2*l1*l2*l3^2 - l1*l2*l3 + 2*l2^2*l3 + 2*l2*l3

def C3 (l1 l2 l3 : Int) : Int := 2*l1^2*l2^2 + 2*l1^2*l2 - 2*l1*l2^2 - 2*l1*l2

/-- The decomposition, as a polynomial identity in l1, l2, l3, m. -/
theorem decomposition (l1 l2 l3 m : Int) :
    l1^2*l2*(l1-1) * G l1 l2 l3 m =
      C0 l1 l2 l3 * ((m+1)*(m+1)*(m+2)) + C1 l1 l2 l3 * ((m+1)*(m+1)*(m+l1+1))
      + C2 l1 l2 l3 * ((m+1)*(m+l2+1)*(m+l1+1)) + C3 l1 l2 l3 * ((m+l3+1)*(m+l2+1)*(m+l1+1)) := by
  simp only [G, C0, C1, C2, C3]; grind

/-! Nonnegativity when l1 = l2+z+1, l2 = l3+y, l3 = x+1: every coefficient below is a natural number. -/
theorem C0_strict (x y z : Nat) : 0 ≤ C0 (x + y + z + 2) (x + y + 1) (x + 1) := by
  have h : C0 (x + y + z + 2) (x + y + 1) (x + 1) = ((x^4*y^2*z + x^4*y^2 + x^4*y*z^2 + 2*x^4*y*z + x^4*y + 4*x^3*y^3*z + 4*x^3*y^3 + 7*x^3*y^2*z^2 + 21*x^3*y^2*z + 14*x^3*y^2 + 3*x^3*y*z^3 + 17*x^3*y*z^2 + 24*x^3*y*z + 10*x^3*y + x^3*z^3 + 2*x^3*z^2 + x^3*z + 6*x^2*y^4*z + 6*x^2*y^4 + 15*x^2*y^3*z^2 + 51*x^2*y^3*z + 36*x^2*y^3 + 12*x^2*y^2*z^3 + 75*x^2*y^2*z^2 + 128*x^2*y^2*z + 65*x^2*y^2 + 3*x^2*y*z^4 + 32*x^2*y*z^3 + 96*x^2*y*z^2 + 102*x^2*y*z + 35*x^2*y + 2*x^2*z^4 + 12*x^2*z^3 + 18*x^2*z^2 + 8*x^2*z + 4*x*y^5*z + 4*x*y^5 + 13*x*y^4*z^2 + 47*x*y^4*z + 34*x*y^4 + 15*x*y^3*z^3 + 99*x*y^3*z^2 + 184*x*y^3*z + 100*x*y^3 + 7*x*y^2*z^4 + 74*x*y^2*z^3 + 242*x*y^2*z^2 + 295*x*y^2*z + 120*x*y^2 + x*y*z^5 + 19*x*y*z^4 + 103*x*y*z^3 + 214*x*y*z^2 + 179*x*y*z + 50*x*y + x*z^5 + 11*x*z^4 + 38*x*z^3 + 47*x*z^2 + 19*x*z + y^6*z + y^6 + 4*y^5*z^2 + 15*y^5*z + 11*y^5 + 6*y^4*z^3 + 41*y^4*z^2 + 80*y^4*z + 45*y^4 + 4*y^3*z^4 + 43*y^3*z^3 + 148*y^3*z^2 + 194*y^3*z + 85*y^3 + y^2*z^5 + 18*y^2*z^4 + 101*y^2*z^3 + 231*y^2*z^2 + 221*y^2*z + 74*y^2 + 2*y*z^5 + 23*y*z^4 + 91*y*z^3 + 151*y*z^2 + 105*y*z + 24*y + z^5 + 9*z^4 + 27*z^3 + 31*z^2 + 12*z : Nat) : Int) := by simp only [C0]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

theorem C1_strict (x y z : Nat) : 0 ≤ C1 (x + y + z + 2) (x + y + 1) (x + 1) := by
  have h : C1 (x + y + z + 2) (x + y + 1) (x + 1) = ((x^4*y^2 + 4*x^4*y*z + 5*x^4*y + x^4*z^2 + x^4*z + 4*x^3*y^3 + 15*x^3*y^2*z + 23*x^3*y^2 + 11*x^3*y*z^2 + 40*x^3*y*z + 31*x^3*y + 2*x^3*z^3 + 10*x^3*z^2 + 8*x^3*z + 6*x^2*y^4 + 21*x^2*y^3*z + 39*x^2*y^3 + 22*x^2*y^2*z^2 + 98*x^2*y^2*z + 87*x^2*y^2 + 8*x^2*y*z^3 + 62*x^2*y*z^2 + 121*x^2*y*z + 66*x^2*y + x^2*z^4 + 10*x^2*z^3 + 28*x^2*z^2 + 19*x^2*z + 4*x*y^5 + 13*x*y^4*z + 29*x*y^4 + 15*x*y^3*z^2 + 80*x*y^3*z + 81*x*y^3 + 7*x*y^2*z^3 + 71*x*y^2*z^2 + 172*x*y^2*z + 108*x*y^2 + x*y*z^4 + 21*x*y*z^3 + 94*x*y*z^2 + 132*x*y*z + 56*x*y + x*z^4 + 8*x*z^3 + 19*x*z^2 + 12*x*z + y^6 + 3*y^5*z + 8*y^5 + 3*y^4*z^2 + 21*y^4*z + 25*y^4 + y^3*z^3 + 19*y^3*z^2 + 59*y^3*z + 42*y^3 + 7*y^2*z^3 + 46*y^2*z^2 + 81*y^2*z + 40*y^2 + y*z^4 + 12*y*z^3 + 39*y*z^2 + 44*y*z + 16*y : Nat) : Int) := by simp only [C1]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

theorem C2_strict (x y z : Nat) : 0 ≤ C2 (x + y + z + 2) (x + y + 1) (x + 1) := by
  have h : C2 (x + y + z + 2) (x + y + 1) (x + 1) = ((2*x^4*y + 4*x^4*z + 4*x^4 + 7*x^3*y^2 + 16*x^3*y*z + 23*x^3*y + 9*x^3*z^2 + 35*x^3*z + 24*x^3 + 9*x^2*y^3 + 23*x^2*y^2*z + 42*x^2*y^2 + 20*x^2*y*z^2 + 91*x^2*y*z + 75*x^2*y + 6*x^2*z^3 + 48*x^2*z^2 + 98*x^2*z + 52*x^2 + 5*x*y^4 + 14*x*y^3*z + 31*x*y^3 + 14*x*y^2*z^2 + 77*x*y^2*z + 76*x*y^2 + 6*x*y*z^3 + 64*x*y*z^2 + 155*x*y*z + 94*x*y + x*z^4 + 18*x*z^3 + 78*x*z^2 + 111*x*z + 48*x + y^5 + 3*y^4*z + 8*y^4 + 3*y^3*z^2 + 21*y^3*z + 25*y^3 + y^2*z^3 + 19*y^2*z^2 + 59*y^2*z + 42*y^2 + 7*y*z^3 + 46*y*z^2 + 81*y*z + 40*y + z^4 + 12*z^3 + 39*z^2 + 44*z + 16 : Nat) : Int) := by simp only [C2]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

theorem C3_strict (x y z : Nat) : 0 ≤ C3 (x + y + z + 2) (x + y + 1) (x + 1) := by
  have h : C3 (x + y + z + 2) (x + y + 1) (x + 1) = ((2*x^4 + 8*x^3*y + 4*x^3*z + 12*x^3 + 12*x^2*y^2 + 12*x^2*y*z + 36*x^2*y + 2*x^2*z^2 + 18*x^2*z + 26*x^2 + 8*x*y^3 + 12*x*y^2*z + 36*x*y^2 + 4*x*y*z^2 + 36*x*y*z + 52*x*y + 6*x*z^2 + 26*x*z + 24*x + 2*y^4 + 4*y^3*z + 12*y^3 + 2*y^2*z^2 + 18*y^2*z + 26*y^2 + 6*y*z^2 + 26*y*z + 24*y + 4*z^2 + 12*z + 8 : Nat) : Int) := by simp only [C3]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

/-! Nonnegativity when l1 = l2 = l3+y+1, l3 = x+1: every coefficient below is a natural number. -/
theorem C0_equal (x y : Nat) : 0 ≤ C0 (x + y + 2) (x + y + 2) (x + 1) := by
  have h : C0 (x + y + 2) (x + y + 2) (x + 1) = ((0 : Nat) : Int) := by simp only [C0]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

theorem C1_equal (x y : Nat) : 0 ≤ C1 (x + y + 2) (x + y + 2) (x + 1) := by
  have h : C1 (x + y + 2) (x + y + 2) (x + 1) = ((x^4*y^2 + 3*x^4*y + 2*x^4 + 4*x^3*y^3 + 20*x^3*y^2 + 30*x^3*y + 14*x^3 + 6*x^2*y^4 + 42*x^2*y^3 + 101*x^2*y^2 + 99*x^2*y + 34*x^2 + 4*x*y^5 + 36*x*y^4 + 120*x*y^3 + 184*x*y^2 + 130*x*y + 34*x + y^6 + 11*y^5 + 47*y^4 + 99*y^3 + 108*y^2 + 58*y + 12 : Nat) : Int) := by simp only [C1]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

theorem C2_equal (x y : Nat) : 0 ≤ C2 (x + y + 2) (x + y + 2) (x + 1) := by
  have h : C2 (x + y + 2) (x + y + 2) (x + 1) = ((2*x^4*y + 2*x^4 + 7*x^3*y^2 + 21*x^3*y + 12*x^3 + 9*x^2*y^3 + 46*x^2*y^2 + 69*x^2*y + 28*x^2 + 5*x*y^4 + 37*x*y^3 + 94*x*y^2 + 94*x*y + 30*x + y^5 + 10*y^4 + 37*y^3 + 62*y^2 + 46*y + 12 : Nat) : Int) := by simp only [C2]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

theorem C3_equal (x y : Nat) : 0 ≤ C3 (x + y + 2) (x + y + 2) (x + 1) := by
  have h : C3 (x + y + 2) (x + y + 2) (x + 1) = ((2*x^4 + 8*x^3*y + 16*x^3 + 12*x^2*y^2 + 48*x^2*y + 46*x^2 + 8*x*y^3 + 48*x*y^2 + 92*x*y + 56*x + 2*y^4 + 16*y^3 + 46*y^2 + 56*y + 24 : Nat) : Int) := by simp only [C3]; push_cast; grind
  rw [h]; exact Int.natCast_nonneg _

end ThreeRow
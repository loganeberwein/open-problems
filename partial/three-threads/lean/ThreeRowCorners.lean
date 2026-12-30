/-! Three rows, two corners (paper, Section 3.13): the coefficient identities behind
      (1-t) N_{l-c} = alpha N_l + beta k W_P + gamma k W_R,
    for all integers b, s, m (a = b+s), and the signs of beta, gamma for t = -x <= 0.
    Core Lean only: no Mathlib import, nothing beyond Lean 4.36.0 itself.
    `G l1 l2 l3 m` is the 3x3 determinant left after pulling (l_i+m)! / ((m+i-1)! (l_i-i+3)!) out of row i of
    det C(l_i+m, m+i-j).  Every identity is the coefficient of t^m, multiplied by (m+l1)(m+l2)(m+l3) and by the
    common denominator; the factor m(m+1)(m+2) belongs to the terms with t^(m-1). -/
namespace ThreeRowCorners

def G (l1 l2 l3 m : Int) : Int :=
  ((l1-1+2)*(l1-1+3))*(((m+2-1)*(l2-2+3))*((m+3-1)*(m+3-2)) - ((m+2-1)*(m+2-2))*((m+3-1)*(l3-3+3)))
  - ((m+1-1)*(l1-1+3))*(((l2-2+2)*(l2-2+3))*((m+3-1)*(m+3-2)) - ((m+2-1)*(m+2-2))*((l3-3+2)*(l3-3+3)))
  + ((m+1-1)*(m+1-2))*(((l2-2+2)*(l2-2+3))*((m+3-1)*(l3-3+3)) - ((m+2-1)*(l2-2+3))*((l3-3+2)*(l3-3+3)))

/-- the cubic of the extreme product W_P (elements c+1, c+1, c+2) and of W_R (elements c+1, 1, 2) -/
def P (c m : Int) : Int := (m+c+1)*(m+c+1)*(m+c+2)
def R (c m : Int) : Int := (m+c+1)*(m+1)*(m+2)

/-- l = (a,a,b), remove the corner of row 3:  (1-t) N = N_l - (s+1)(s+2) t k W_P -/
theorem aab_row3 (a b s m : Int) (h : a = b + s) :
    b * (G a a (b-1) m * ((m+a)*(m+a))) =
      G a a b m * ((m+a)*(m+a)*(m+b)) - (s+1)*(s+2) * (P a (m-1) * (m*(m+1)*(m+2))) := by
  subst h; simp only [G, P]; grind

/-- l = (a,b,b), remove the corner of row 3 -/
theorem abb_row3 (a b s m : Int) (h : a = b + s) :
    4*b*(b+1) * (b * (G a b (b-1) m * ((m+a)*(m+b)))) =
      (4*b*b+4*b) * (G a b b m * ((m+a)*(m+b)*(m+b)))
      - (b*b*s+b*b+b*s*s-2*b*s-3*b-s*s-3*s-2) * (G a b b (m-1) * (m*(m+1)*(m+2)))
      - 2*((s+1)*(a+2)*(3*b+2*s+1)) * (P b (m-1) * (m*(m+1)*(m+2)))
      + s*(b-1)*(s-1)*(s+1)*(a+2) * (R b (m-1) * (m*(m+1)*(m+2))) := by
  subst h; simp only [G, P, R]; grind

/-- l = (a,b,b), remove the corner of row 1 -/
theorem abb_row1 (a b s m : Int) (h : a = b + s) :
    2*s*(a-2)*(a-1) * ((a+2) * (G (a-1) b b m * ((m+b)*(m+b)))) =
      (a+2)*(2*b*s-3*b+2*s*s-4*s+3) * (G a b b m * ((m+a)*(m+b)*(m+b)))
      + 6*(a+2)*(b-1) * (P b m * ((m+a)*(m+b)*(m+b)))
      - 2*(a+2)*(s*(s-1)*(s-2)*(a+1)) * (P b (m-1) * (m*(m+1)*(m+2)))
      - 3*s*(s-1)*(a+2)*(3*b+2*s+1) * (R b m * ((m+a)*(m+b)*(m+b))) := by
  subst h; simp only [G, P, R]; grind

/-- l = (a,a,b), remove the corner of row 2 -/
theorem aab_row2 (a b s m : Int) (h : a = b + s) :
    2*s*a*(a-2)*(a-1) * ((a+1) * (G a (a-1) b m * ((m+a)*(m+b)))) =
      a*(2*b*b*s-2*b*s*(-2*s+3)+12*b+2*s*s*s-6*s*s+4*s-12) * (G a a b m * ((m+a)*(m+a)*(m+b)))
      - a*(b*b*s*s-b*b*s+2*b*s*s*s+b*s*s-3*b*s+s*s*s*s+2*s*s*s-7*s*s+4*s) * (G a a b (m-1) * (m*(m+1)*(m+2)))
      - 24*b*(b-1) * (P a m * ((m+a)*(m+a)*(m+b))) - 6*b*(b-1)*(a*s*(s-1)) * (P a (m-1) * (m*(m+1)*(m+2)))
      - 12*s*(a+1)*(a+2)*(b-1) * (R a m * ((m+a)*(m+a)*(m+b)))
      + s*(a+1)*(a+2)*(a*s*(s-1)*(s+1)) * (R a (m-1) * (m*(m+1)*(m+2))) := by
  subst h; simp only [G, P, R]; grind

/-! Signs, with b = y+1, s = z+1, t = -x.  beta >= 0 and gamma <= 0 (numerators; the denominators are positive). -/
theorem abb_row1_beta (x y z : Nat) : (0:Int) ≤ (x:Int)*(((z:Int)+1)*z*((z:Int)-1)*((y:Int)+z+3)) + 3*y := by
  have h : (0:Int) ≤ ((z:Int)+1)*z*((z:Int)-1) := by
    rcases z with _ | z
    · simp
    · have : ((((z+1 : Nat) : Int)+1)*((z+1 : Nat):Int)*(((z+1 : Nat):Int)-1)) = (((z+2)*(z+1)*z : Nat) : Int) := by push_cast; grind
      rw [this]; exact Int.natCast_nonneg _
  exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg x) (Int.mul_nonneg h (by omega))) (by omega)
/-- the only sign that fails: beta for (a,a,b), row 2, is a positive multiple of a s (s-1) x - 4 -/
theorem aab_row2_beta (a s x : Int) (h : 4 ≤ a*s*(s-1)*x) : 0 ≤ -(a*s*(s-1)*(-x) + 4) := by grind
end ThreeRowCorners

/-! Algebra behind the two-row and hook corner theorems (paper, Section 3.11).
    Core Lean only (no Mathlib). `K, A, B, H, t` are the values of the polynomials at one real point; the identities are
    stated over `Int` in cleared form, hence hold in every commutative ring by the same normal form. -/
namespace TwoCorner

/-- coefficient identity for the two-row contiguity relation
    `(a+1)s(s-1) t B = (2b + (s(s^2-1)-2b) t - s(s^2-1) t^2) K + b(-2 + s(s+1) t) A`, `s = a-b`,
    in units of `f_i = C(a,i)C(b,i)/(i+1)`; f2,f1,f0 are f_{i-2}, f_{i-1}, f_i up to one common factor. -/
theorem two_row_contiguity (a b i s : Int) (hs : s = a - b) :
    let f2 := (i-1)*i*(i*(i+1))
    let f1 := (a-i+2)*(b-i+2)*(i*(i+1))
    let f0 := (a-i+1)*(b-i+1)*((a-i+2)*(b-i+2))
    let k := fun j : Int => (a-j)*(b-j)*(a-1+j*(a-b-1))
    let u := fun j : Int => b*(a-j)*(a-1+j*(a-b-2))
    let v := fun j : Int => (a-1)*(b-j)*(a+j*(a-b))
    (a+1)*s*(s-1)*(f1*v (i-1)) =
      2*b*(f0*k i) + (s*(s*s-1)-2*b)*(f1*k (i-1)) - s*(s*s-1)*(f2*k (i-2))
        + b*(-2*(f0*u i) + s*(s+1)*(f1*u (i-1))) := by
  subst hs; intros; grind

/-- coefficient identity for the hook relation `(p+1)B = (q+1)A + (p-q)(1-t)K`, in units of C(p+1,i)C(q+1,i);
    A = n(p,q+1), B = n(p+1,q), K = n(p,q), n(x,y) = sum C(x,i)C(y,i)t^i. -/
theorem hook_contiguity (p q i : Int) :
    let g1 := i*i
    let g0 := (p+2-i)*(q+2-i)
    (p+1)*((p+1)*(q+1-i)*g0) =
      (q+1)*((q+1)*(p+1-i)*g0) + (p-q)*((p+1-i)*(q+1-i)*g0 - (p+2-i)*(q+2-i)*g1) := by
  intros; grind

/-- value of `Q = A B - K H` where `H = A + B - (1-t)K` and `A = 0` -/
theorem Q_at_zero (A B K H t : Int) (hH : H = A + B - (1-t)*K) (hA : A = 0) :
    A*B - K*H = K*((1-t)*K - B) := by subst hA; subst hH; grind

/-- two rows: at a zero of A,  t(a+1)s(s-1) Q = -b(1-t)(2 - s(s-1)t) K^2 -/
theorem two_row_Q_at_zero_A (a b s t K A B H : Int) (hs : s = a - b) (hA : A = 0)
    (hH : H = A + B - (1-t)*K)
    (hrel : (a+1)*s*(s-1)*t*B = (2*b + (s*(s*s-1)-2*b)*t - s*(s*s-1)*t*t)*K + b*(-2+s*(s+1)*t)*A) :
    t*(a+1)*s*(s-1)*(A*B-K*H) = -(b*(1-t)*(2 - s*(s-1)*t))*(K*K) := by
  subst hA; subst hH; have : a = b + s := by omega
  subst this; grind

/-- two rows: at a zero of B,  b(2 - s(s+1)t) Q = (-t)(1-t)(a-1)... in cleared form -/
theorem two_row_Q_at_zero_B (a b s t K A B H : Int) (hs : s = a - b) (hB : B = 0)
    (hH : H = A + B - (1-t)*K)
    (hrel : (a+1)*s*(s-1)*t*B = (2*b + (s*(s*s-1)-2*b)*t - s*(s*s-1)*t*t)*K + b*(-2+s*(s+1)*t)*A) :
    b*(2 - s*(s+1)*t)*(A*B-K*H) = -(t*(1-t)*s*(s+1)*(a-1))*(K*K) := by
  subst hB; subst hH; have : a = b + s := by omega
  subst this; grind

/-- hooks: at a zero of A, (p+1) Q = (q+1)(1-t) K^2 -/
theorem hook_Q_at_zero_A (p q t K A B H : Int) (hA : A = 0) (hH : H = A + B - (1-t)*K)
    (hrel : (p+1)*B = (q+1)*A + (p-q)*(1-t)*K) :
    (p+1)*(A*B-K*H) = (q+1)*(1-t)*(K*K) := by subst hA; subst hH; grind

/-- FKG symmetrisation: with U = x - x', V = y - y' the four mixed terms collapse -/
theorem fkg_symm (x y x' y' : Int) : x*y + x'*y' - x*y' - x'*y = (x-x')*(y-y') := by grind
end TwoCorner

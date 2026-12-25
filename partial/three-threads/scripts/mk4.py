import sympy as sp
from sym4b import *
s=solve()
open('s4formulas.py','w').write("def S(l1,l2,l3): return ["+",\n ".join(str(c) for c in s)+"]\n")
for nm,sub in (('l3=1,l1>l2',{l1:y+z+3,l2:y+2,l3:1}),):
    r=[]
    for c in s:
        n,d=sp.fraction(sp.factor(sp.cancel(c.subs(sub,simultaneous=True))))
        if n==0:r.append('zero');continue
        cn=sp.Poly(sp.expand(n),y,z).coeffs();cd=sp.Poly(sp.expand(d),y,z).coeffs();r.append((min(cn)>=0 and min(cd)>0) or (max(cn)<=0 and max(cd)<0))
    print(nm,r)
# Lean file
D=l1**3*l2**2*l3*(l1-1); f=lambda e:str(sp.horner(sp.expand(e))) .replace('**','^') if sp.expand(e).free_symbols else str(e)
T0=sp.expand(sp.cancel(s[0]*l1**3*(l1-1)/((l1+1)*(l1+2)*(l1+3)*(l1-l2)*(l1-l3))))
C=[T0]+[sp.expand(sp.cancel(u*k)) for u,k in zip(s[1:],[l1**3*l2**2*(l1-1),l1**3*l2**2*l3,l1**2*l2*l3,l1])]
o=['''/-
Natural descents for shapes (l1,l2,l3,1): algebraic core, core Lean 4.36.0 only.
`h` is the quartic left after dividing the 4x4 determinant by (m+2)(m+3) (given in expanded form in m).
With s0..s4 the coefficients of the paper: s0 = (l1+1)(l1+2)(l1+3)(l1-l2)(l1-l3) S0/(l1^3(l1-1)), s1 = S1/(l1^3 l2^2 (l1-1)),
s2 = S2/(l1^3 l2^2 l3), s3 = S3/(l1^2 l2 l3), s4 = S4/l1.
-/
namespace FourRowOne
macro "nonneg" : tactic => `(tactic| repeat' first
  | assumption | decide | apply Int.add_nonneg | apply Int.mul_nonneg | apply Int.pow_nonneg)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
''']
E=lambda i,j,L:'*'.join([f'(m+{i}-{t})' for t in range(1,j)]+[f'({L[i-1]}-{i}+{q})' for q in range(j+1,5)])
L=['l1','l2','l3','1']
def dt(rows,cols):
    i=rows[0]
    if len(rows)==1:return f'({E(i,cols[0],L)})'
    return '('+' '.join(('- ' if k%2 else ('+ ' if k else ''))+f'({E(i,c,L)})*{dt(rows[1:],cols[:k]+cols[k+1:])}' for k,c in enumerate(cols))+')'
o.append('def G (l1 l2 l3 m : Int) : Int :=\n  '+dt([1,2,3,4],[1,2,3,4])+'\n')
P=sp.Poly(h,m)
o.append('def h (l1 l2 l3 m : Int) : Int :=\n  '+' + '.join(f'({f(P.coeff_monomial(m**i))})*m^{i}' for i in range(5))+'\n')
o.append('theorem G_eq (l1 l2 l3 m : Int) : G l1 l2 l3 m = (m+2)*(m+3)*h l1 l2 l3 m := by\n  simp only [G, h]; grind\n')
for i,u in enumerate(C):o.append(f'def S{i} (l1 l2 l3 : Int) : Int := {f(u)}\n')
o.append('''theorem decomposition (l1 l2 l3 m : Int) :
    l1^3*l2^2*l3*(l1-1) * h l1 l2 l3 m =
      l2^2*l3*(l1+1)*(l1+2)*(l1+3)*(l1-l2)*(l1-l3)*S0 l1 l2 l3 * ((m+1)^3*(m+2)) + l3*S1 l1 l2 l3 * ((m+1)^3*(m+l1+1))
      + (l1-1)*S2 l1 l2 l3 * ((m+1)^2*(m+l2+1)*(m+l1+1)) + l1*l2*(l1-1)*S3 l1 l2 l3 * ((m+1)*(m+l3+1)*(m+l2+1)*(m+l1+1))
      + l1^2*l2^2*l3*(l1-1)*S4 l1 l2 l3 * ((m+2)*(m+l3+1)*(m+l2+1)*(m+l1+1)) := by
  simp only [h, S0, S1, S2, S3, S4]; grind
''')
for nm,sub,v in (('strict',{l1:x+y+z+3,l2:x+y+2,l3:x+2},'x y z'),('equal',{l1:x+y+3,l2:x+y+3,l3:x+2},'x y'),('one_strict',{l1:y+z+3,l2:y+2,l3:sp.Integer(1)},'y z')):
    o.append('/-! l1 = %s, l2 = %s, l3 = %s -/'%tuple(f(sub[q]) for q in(l1,l2,l3)))
    for i,u in enumerate(C):
        e=sp.expand(u.subs(sub,simultaneous=True));assert e==0 or min(sp.Poly(e,x,y,z).coeffs())>=0
        ar=' '.join('('+f(sub[q])+')' for q in(l1,l2,l3))
        hyp=' '.join(f'(h{w} : 0 ≤ {w})' for w in v.split())
        o.append(f'theorem S{i}_{nm} ({v} : Int) {hyp} : 0 ≤ S{i} {ar} := by\n  have h : S{i} {ar} = {f(e)} := by simp only [S{i}]; grind\n  rw [h]; nonneg\n')
o.append('''/-! (a,a,1,1), a >= 3: h = (a+1)(a+2)(m+2)(m+a+1) q, and a^2 q is a nonnegative combination of three box products. -/
def q (a m : Int) : Int := (a^2+a)*m^2 + (3*a^2+11*a)*m + (2*a^2+10*a+12)
theorem h_aa11 (a m : Int) : h a a 1 m = (a+1)*(a+2)*(m+2)*(m+a+1)*q a m := by simp only [h, q]; grind
theorem q_decomposition (a m : Int) :
    a^2 * q a m = (a^4-9*a^2+12)*(m+1)^2 + (a^3+9*a^2-12*a-12)*((m+1)*(m+a+1)) + 12*a*((m+2)*(m+a+1)) := by
  simp only [q]; grind
theorem q_coeffs (n : Nat) : 0 ≤ ((n:Int)+3)^4-9*((n:Int)+3)^2+12 ∧ 0 ≤ ((n:Int)+3)^3+9*((n:Int)+3)^2-12*((n:Int)+3)-12 := by
  constructor
  · have e : ((n:Int)+3)^4-9*((n:Int)+3)^2+12 = ((n^4+12*n^3+45*n^2+54*n+12 : Nat) : Int) := by push_cast; grind
    rw [e]; exact Int.natCast_nonneg _
  · have e : ((n:Int)+3)^3+9*((n:Int)+3)^2-12*((n:Int)+3)-12 = ((n^3+18*n^2+69*n+60 : Nat) : Int) := by push_cast; grind
    rw [e]; exact Int.natCast_nonneg _

/-! (l,l,l,1), l >= 3. -/
theorem h_lll1 (l m : Int) : h l l l m = 2*(l+1)*(l+2)*(m+l+1)^2*(m+l+2)*((l-3)*(m+1)+3*(m+2)) := by simp only [h]; grind
''')
o.append('end FourRowOne');open('../lean/FourRowOne.generated.lean','w').write('\n'.join(o))

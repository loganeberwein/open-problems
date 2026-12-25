import sympy as sp
from r3 import G,m,x,y,z
from chain import chain,l1,l2,l3
c=chain(l1+1); D=l1**2*l2*(l1-1)
C=[sp.expand(sp.cancel(u*D)) for u in c]; g=G((l1,l2,l3))
f=lambda e:str(sp.expand(e)).replace('**','^')
out=['''/-
Three-row natural descents: the algebraic core, checked by core Lean 4.36.0 (no Mathlib).
l1 >= l2 >= l3 are the row lengths. `G` is the 3x3 determinant left after pulling the factors
(m+i)(m+i+1)...(m+l_i) out of det C(l_i+m, m+i-j). `C0..C3` are the coefficients c0..c3 times l1^2*l2*(l1-1).
-/
namespace ThreeRow
''']
E=lambda i,j: ('*'.join([f'(m+{i}-{t})' for t in range(1,j)]+[f'(l{i}-{i}+{q})' for q in range(j+1,4)]))
out.append('def G (l1 l2 l3 m : Int) : Int :=')
a=[[f'({E(i,j)})' for j in range(1,4)] for i in range(1,4)]
out.append(f'  {a[0][0]}*({a[1][1]}*{a[2][2]} - {a[1][2]}*{a[2][1]})\n  - {a[0][1]}*({a[1][0]}*{a[2][2]} - {a[1][2]}*{a[2][0]})\n  + {a[0][2]}*({a[1][0]}*{a[2][1]} - {a[1][1]}*{a[2][0]})\n')
for i,u in enumerate(C): out.append(f'def C{i} (l1 l2 l3 : Int) : Int := {f(u)}\n')
out.append('''/-- The decomposition, as a polynomial identity in l1, l2, l3, m. -/
theorem decomposition (l1 l2 l3 m : Int) :
    l1^2*l2*(l1-1) * G l1 l2 l3 m =
      C0 l1 l2 l3 * ((m+1)*(m+1)*(m+2)) + C1 l1 l2 l3 * ((m+1)*(m+1)*(m+l1+1))
      + C2 l1 l2 l3 * ((m+1)*(m+l2+1)*(m+l1+1)) + C3 l1 l2 l3 * ((m+l3+1)*(m+l2+1)*(m+l1+1)) := by
  simp only [G, C0, C1, C2, C3]; grind
''')
for nm,sub,args in (('strict',{l1:x+1+y+z+1,l2:x+1+y,l3:x+1},'l1 = l2+z+1, l2 = l3+y, l3 = x+1'),('equal',{l1:x+1+y+1,l2:x+1+y+1,l3:x+1},'l1 = l2 = l3+y+1, l3 = x+1')):
    out.append(f'/-! Nonnegativity when {args}: every coefficient below is a natural number. -/')
    for i,u in enumerate(C):
        e=sp.expand(u.subs(sub,simultaneous=True)); assert e==0 or min(sp.Poly(e,x,y,z).coeffs())>=0
        v='x y z' if nm=='strict' else 'x y'
        ar=' '.join('('+f(sub[l])+')' for l in (l1,l2,l3))
        out.append(f'theorem C{i}_{nm} ({v} : Nat) : 0 ≤ C{i} {ar} := by\n  have h : C{i} {ar} = (({f(e)} : Nat) : Int) := by simp only [C{i}]; push_cast; grind\n  rw [h]; exact Int.natCast_nonneg _\n')
out.append('end ThreeRow')
open('ThreeRow.generated.lean','w').write('\n'.join(out))

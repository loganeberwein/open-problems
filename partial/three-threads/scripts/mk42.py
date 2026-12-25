import pickle,sympy as sp
from sym4b import m,l1,l2,l3,l,x,y,z
from sym42 import h2
s=pickle.load(open('s42.pkl','rb'))
open('s42formulas.py','w').write("def S(l1,l2,l3): return ["+",\n ".join(str(c) for c in s)+"]\n")
den=[l1**3*(l1-1)**2,l1**3*l2**2*(l1-1)**2*(l2-1),l1**3*l2**2*l3*(l1-1)*(l2-1),l1**2*l2*l3*(l1-1)*(l2-1),l1**2*l2*l3,l1]
pre=(l1+1)*(l1+2)*(l1+3)*(l1-l2)*(l1-l3)
C=[sp.expand(sp.cancel(e*d)) for e,d in zip(s,den)];C[0]=sp.expand(sp.cancel(C[0]/pre))
f=lambda e:str(sp.horner(sp.expand(e))).replace('**','^') if sp.expand(e).free_symbols else str(e)
regs=[('generic',(x+y+z+4,x+y+3,x+2),'x y z'),('eq12',(x+y+5,x+y+5,x+3),'x y'),('eq12near',(x+6,x+6,x+5),'x'),('eq23',(x+y+5,x+4,x+4),'x y'),('c33',(y+5,sp.Integer(3),sp.Integer(3)),'y'),('aa2',(y+6,y+6,sp.Integer(2)),'y'),('a22',(y+7,sp.Integer(2),sp.Integer(2)),'y')]
src=open('../lean/FourRowOne.lean').read()
o=['''/-
Natural descents for shapes (l1,l2,l3,2): algebraic core, core Lean 4.36.0 only.
`h` is the quintic left after dividing the 4x4 determinant by m+3. With s0..s5 the coefficients of the paper:
s0 = (l1+1)(l1+2)(l1+3)(l1-l2)(l1-l3) S0/(l1^3(l1-1)^2), s1 = S1/(l1^3 l2^2 (l1-1)^2 (l2-1)),
s2 = S2/(l1^3 l2^2 l3 (l1-1)(l2-1)), s3 = S3/(l1^2 l2 l3 (l1-1)(l2-1)), s4 = S4/(l1^2 l2 l3), s5 = S5/l1.
-/
namespace FourRowTwo
macro "nonneg" : tactic => `(tactic| repeat' first
  | assumption | decide | apply Int.add_nonneg | apply Int.mul_nonneg | apply Int.pow_nonneg)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
''']
E=lambda i,j,L:'*'.join([f'(m+{i}-{t})' for t in range(1,j)]+[f'({L[i-1]}-{i}+{q})' for q in range(j+1,5)])
L=['l1','l2','l3','2']
def dt(rows,cols):
    i=rows[0]
    if len(rows)==1:return f'({E(i,cols[0],L)})'
    return '('+' '.join(('- ' if k%2 else ('+ ' if k else ''))+f'({E(i,c,L)})*{dt(rows[1:],cols[:k]+cols[k+1:])}' for k,c in enumerate(cols))+')'
o.append('def G (l1 l2 l3 m : Int) : Int :=\n  '+dt([1,2,3,4],[1,2,3,4])+'\n')
P=sp.Poly(h2,m)
o.append('def h (l1 l2 l3 m : Int) : Int :=\n  '+' + '.join(f'({f(P.coeff_monomial(m**i))})*m^{i}' for i in range(6))+'\n')
o.append('theorem G_eq (l1 l2 l3 m : Int) : G l1 l2 l3 m = (m+3)*h l1 l2 l3 m := by\n  simp only [G, h]; grind\n')
for i,u in enumerate(C):o.append(f'def S{i} (l1 l2 l3 : Int) : Int := {f(u)}\n')
D=l1**3*l2**2*l3*(l1-1)**2*(l2-1)
co=[str(sp.factor(sp.cancel(D/d))).replace('**','^') for d in den]
B=['(m+1)^3*(m+2)^2','(m+1)^3*(m+2)*(m+l1+1)','(m+1)^2*(m+2)*(m+l2+1)*(m+l1+1)','(m+1)^2*(m+l3+1)*(m+l2+1)*(m+l1+1)','(m+1)*(m+3)*(m+l3+1)*(m+l2+1)*(m+l1+1)','(m+2)*(m+3)*(m+l3+1)*(m+l2+1)*(m+l1+1)']
o.append('theorem decomposition (l1 l2 l3 m : Int) :\n    l1^3*l2^2*l3*(l1-1)^2*(l2-1) * h l1 l2 l3 m =\n      '+'\n      + '.join(('((l1+1)*(l1+2)*(l1+3)*(l1-l2)*(l1-l3))*' if i==0 else '')+f'({co[i]})*S{i} l1 l2 l3 * ({B[i]})' for i in range(6))+' := by\n  simp only [h, S0, S1, S2, S3, S4, S5]; grind\n')
for nm,sub,v in regs:
    o.append('/-! l1 = %s, l2 = %s, l3 = %s -/'%tuple(f(q) for q in sub))
    for i,u in enumerate(C):
        e=sp.expand(u.subs(dict(zip((l1,l2,l3),sub)),simultaneous=True));mn=0 if e==0 else min(sp.Poly(e,x,y,z).coeffs())
        if mn<0:
            if i==0 and (sub[0]-sub[1])==0: continue
            print('NEG',nm,i,mn);continue
        ar=' '.join('('+f(q)+')' for q in sub);hyp=' '.join(f'(h{w} : 0 ≤ {w})' for w in v.split())
        o.append(f'theorem S{i}_{nm} ({v} : Int) {hyp} : 0 ≤ S{i} {ar} := by\n  have h : S{i} {ar} = {f(e)} := by simp only [S{i}]; grind\n  rw [h]; nonneg\n')
o.append('''/-! (l,l,l,2) -/
theorem h_lll2 (l m : Int) : h l l l m = 2*(l+1)*(m+l+1)^2*(m+l+2)*
    (12*(m+1)^2 + (l^2-4*l-18)*((m+1)*(m+2)) + (3*l+6)*((m+2)*(m+3))) := by simp only [h]; grind
theorem lll2_coeff (n : Int) (hn : 0 ≤ n) : 0 ≤ (n+7)^2-4*(n+7)-18 := by
  have e : (n+7)^2-4*(n+7)-18 = n^2+10*n+3 := by grind
  rw [e]; nonneg
end FourRowTwo''')
open('../lean/FourRowTwo.generated.lean','w').write('\n'.join(o))

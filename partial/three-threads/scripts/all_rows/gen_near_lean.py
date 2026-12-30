from math import comb,factorial
class X:
    def __init__(s,k,*a):s.k,s.a=k,a
    def l(s):return {'v':'(.v %s)','c':'(.c %s)'}[s.k]%s.a[0] if s.k in 'vc' else '(.%s %s %s)'%(s.k,s.a[0].l(),s.a[1].l())
    def i(s):return {0:'b',1:'d',4:'m'}[s.a[0]] if s.k=='v' else str(s.a[0]) if s.k=='c' else '(%s %s %s)'%(s.a[0].i(),dict(add='+',sub='-',mul='*')[s.k],s.a[1].i())
    def e(s,r):
        if s.k=='v':return (r[s.a[0]],0)
        if s.k=='c':return (s.a[0],0)
        a,b=s.a[0].e(r),s.a[1].e(r)
        return (a[0]+b[0],a[1]+b[1]) if s.k=='add' else (a[0]+b[1],a[1]+b[0]) if s.k=='sub' else (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    __add__=lambda s,o:X('add',s,o);__sub__=lambda s,o:X('sub',s,o);__mul__=lambda s,o:X('mul',s,o)
c=lambda n:X('c',n);b,d,m=X('v',0),X('v',1),X('v',4)
def pr(L):
    r=None
    for x in L:r=x if r is None else r*x
    return r or c(1)
def en(l,i,j):return pr([(m+c(i))-c(s) for s in range(1,j)]+[(l-c(i))+c(s) for s in range(j+1,6)])
class D:   # value of the 5x5 determinant, only for the evaluation points
    def __init__(s,L):s.L=L
    def e(s,r):
        def dt(i,cs):
            if i==6:return (1,0)
            t=(0,0)
            for k,j in enumerate(cs):
                a,q=en(s.L[i-1],i,j).e(r),dt(i+1,cs[:k]+cs[k+1:]);z=(a[0]*q[0]+a[1]*q[1],a[0]*q[1]+a[1]*q[0]);t=(t[0]+z[1],t[1]+z[0]) if k%2 else (t[0]+z[0],t[1]+z[1])
            return t
        return dt(1,(1,2,3,4,5))
K=4;out='''import PolyCheck5
/- Theorem 3.17 (near-rectangles) for k = 5: the two polynomial identities, for all integers b, d, m. Core Lean 4.36.0, no Mathlib. -/
open PolyCheck
namespace NearRectangle
set_option maxRecDepth 100000
def rho (b d m : Int) : Nat → Int := fun i => match i with | 0 => b | 1 => d | 4 => m | _ => 0
'''
def thm(nm,L,left,rhs):
    r=[1]*5
    def val():
        g=D(L).e(r);a=left.e(r);x=(a[0]*g[0]+a[1]*g[1],a[0]*g[1]+a[1]*g[0]);y=rhs.e(r);return x,y
    for j in range(5):x,y=val();r[j]=1<<(sum(x)+sum(y)).bit_length()
    x,y=val();assert x[0]-x[1]==y[0]-y[1]
    G='G5E '+' '.join(q.l() for q in L)+' (.v 4)'
    return '''theorem %s (b d m : Int) : %s * G5 %s m = %s :=  by
  have h := chk_sound (.mul %s (%s)) %s %s (by decide +kernel) (rho b d m)
  simp only [E.eval, G5E_eval, rho] at h
  exact h
'''%(nm,left.i(),' '.join(q.i() for q in L),rhs.i(),left.l(),G,rhs.l(),' '.join('(2^%d)'%(x.bit_length()-1) for x in r))
def terms(h,coef,extra=None):
    r=None
    for j in range(K+1):
        t=coef(j)*pr([m+c(s) for s in range(1,j+1)]+[(m+h)+c(s) for s in range(j+1,K+1)]);r=t if r is None else r+t
    return r
F=lambda h:pr([(m+h)+c(s) for s in range(1,K) for _ in range(K-s)])
C0=1*2*6  # constant prod_{s<K} s!
ff=pr
A=c(C0)*(F(b)*terms(b,lambda j:c(comb(K,j)*factorial(K)//factorial(j))*pr([d-c(i) for i in range(j)])))
a=b+d
B=c(C0)*(F(a)*terms(a,lambda j:(b if j<K else a+c(K))*(c(factorial(K)//factorial(j))*pr([d+c(i) for i in range(j)]))))
out+=thm('long_first_row',[a,b,b,b,b],c(1),A)+thm('short_last_row',[a,a,a,a,b],a,B)+'end NearRectangle\n'
open('../../lean/five_rows/NearRectangle5.lean','w').write(out)

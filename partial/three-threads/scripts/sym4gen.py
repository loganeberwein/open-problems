import sympy as sp,pickle
from sym4b import Gdet,m,x,y,z,l1,l2,l3
l4,w=sp.symbols('l4 w')
G=Gdet((l1,l2,l3,l4));L=[None]+[m+q+1 for q in(l1,l2,l3,l4)]
P=sp.Poly
F=lambda e:sp.factor(sp.cancel(e))
def qd(R,lin): # divide polynomial in m by linear
    q,r=sp.div(sp.Poly(sp.cancel(R),m),sp.Poly(lin,m));assert sp.cancel(r.as_expr())==0;return q.as_expr()
def solve():
    a,b,c,d=L[1:]
    s0=F(G.subs(m,-l1-1)/((m+1)**3*(m+2)**2*(m+3)).subs(m,-l1-1));R=qd(sp.expand(G)-s0*sp.expand((m+1)**3*(m+2)**2*(m+3)),a)
    # R = s1(m+1)^3(m+2)^2 + s2(m+1)^3(m+2)b + s3(m+1)^3 b c + [s4(m+1)^2+s5(m+1)(m+3)+s6(m+2)(m+3)] b c d
    s6=F(R.subs(m,-1)/(2*l2*l3*l4));R=qd(R-s6*(m+2)*(m+3)*b*c*d,m+1)
    s1=F(R.subs(m,-l2-1)/((m+1)**2*(m+2)**2).subs(m,-l2-1)); 
    s5=F(R.subs(m,-1)/(2*l2*l3*l4))
    # remaining s2,s3,s4:  R = s1(m+1)^2(m+2)^2+s2(m+1)^2(m+2)b+s3(m+1)^2bc+[s4(m+1)+s5(m+3)]bcd
    R=qd(R-s5*(m+3)*b*c*d,m+1);R=qd(R-s1*(m+1)*(m+2)**2,b)
    # R = s2(m+1)(m+2)+s3(m+1)c+s4 c d
    s4=F(R.subs(m,-1)/(l3*l4));R=qd(R-s4*c*d,m+1);s2=F(R.subs(m,-l3-1)/(1-l3));s3=F(sp.cancel((R-s2*(m+2))/c))
    return [s0,s1,s2,s3,s4,s5,s6]
if __name__=="__main__":
    import time;T=time.time();s=solve();pickle.dump(s,open('s4g.pkl','wb'));print('t',time.time()-T)
    for i,e in enumerate(s):
        n,d=sp.fraction(e);print('s%d'%i,'den',d,'| num',[(str(p) if len(str(p))<90 else 'deg%d,%dterms'%(sp.Poly(p,l1,l2,l3,l4).total_degree(),len(sp.Poly(p,l1,l2,l3,l4).terms())),k) for p,k in sp.factor_list(n)[1]],flush=True)

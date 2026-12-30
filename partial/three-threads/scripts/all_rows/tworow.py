# generic contiguity for two rows: N_(a,b)=sum C(a,i)C(b,i)(a+i(a-b-1))/(a(i+1)) t^i
from sympy import *
t,a,b,i=symbols('t a b i')
def co(A,B,k): return binomial(A,k)*binomial(B,k)*Rational(A+k*(A-B-1),A*(k+1))
def Nab(A,B): return sum(co(A,B,k)*t**k for k in range(B+1))
import sys

from two import N2
if __name__=='__main__':
    print('formula ok',all(expand(Nab(x,y)-N2(x,y))==0 for x in range(1,11) for y in range(1,x+1)))
    # express K,A,B in basis F=2F1(-a,-b;2;t), G=theta F, mod the ODE. theta(theta+1)F=t(theta-a)(theta-b)F
    # coefficient ratios to f_i=C(a,i)C(b,i)/(i+1):
    # H: (a+i(a-b-1))/a ; A=N(a-1,b): C(a-1,i)=C(a,i)(a-i)/a ; B=N(a,b-1): (b-i)/b ; K: both
    rH=(a+i*(a-b-1))/a
    rA=(a-i)/a*(a-1+i*(a-b-2))/(a-1)
    rB=(b-i)/b*(a+i*(a-b))/a
    rK=(a-i)*(b-i)/(a*b)*(a-1+i*(a-b-1))/(a-1)
    # theta^2 F = (t(ab F-(a+b)G) - G)/(1-t);  operator: vector (u,v) meaning uF+vG
    def th(w):
        u,v=w
        return (together(t*diff(u,t)+v*t*a*b/(1-t)),together(u+t*diff(v,t)-v*(1+t*(a+b))/(1-t)))
    def ap(r):
        cs=Poly(expand(r),i).all_coeffs()[::-1];w=(Integer(1),Integer(0));s=[0,0]
        for c in cs: s=[s[0]+c*w[0],s[1]+c*w[1]];w=th(w)
        return [factor(x) for x in s]
    H,A,B,K=map(ap,(rH,rA,rB,rK))
    print('H=A+B-(1-t)K',[simplify(H[j]-A[j]-B[j]+(1-t)*K[j]) for j in (0,1)])
    det=lambda x,y:factor(x[0]*y[1]-x[1]*y[0])
    KA,KB,AB=det(K,A),det(K,B),det(A,B)
    print('W(K,A)=',KA);print('W(K,B)=',KB);print('W(A,B)=',AB)
    # B = beta K + alpha A ; beta=W(B,A)/W(K,A)
    beta=factor(-AB/KA);print('beta',beta);print('1-t-beta =',factor(1-t-beta))
    beta2=factor(AB/KB);print('sym 1-t-beta2 =',factor(1-t-beta2))

from sympy import *
t=symbols('t')
def Nn(a,b):
    if b==0:return Integer(1)
    return sum(Rational(int(binomial(a,i)*binomial(b,i)*(a+(a-b-1)*i if False else 0)),1) for i in [0]) 
def om2(a,b,m):return binomial(a+m,m)*binomial(b+m,m)-binomial(a+m,m-1)*binomial(b+m,m+1) if m>0 else Integer(1)
def N2(a,b):
    n=a+b;return Poly(sum(sum((-1)**j*binomial(n+1,j)*om2(a,b,i-j) for j in range(i+1))*t**i for i in range(b+2)),t).as_expr()
# relation p K+q A+r B=0 with small degrees
def rel(a,b,d):
    K,A,B=N2(a-1,b-1),N2(a-1,b),N2(a,b-1);u=symbols('u0:%d'%(3*(d+1)));e=sum((sum(u[i*(d+1)+j]*t**j for j in range(d+1))*f for i,f in enumerate((K,A,B))),Integer(0))
    s=solve(Poly(expand(e),t).coeffs(),u,dict=True)[0];free=[x for x in u if x not in s];v=[x.subs(s) if x in s else x for x in u];return free,[factor(sum(s.get(u[i*(d+1)+j],u[i*(d+1)+j])*t**j for j in range(d+1))) for i in range(3)]
if __name__=="__main__":
    pass

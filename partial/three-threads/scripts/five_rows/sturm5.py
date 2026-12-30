from math import comb
import sympy as sp
t=sp.symbols('t')
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def dt(M):return M[0][0] if len(M)==1 else sum((-1)**j*M[0][j]*dt([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
def om(l,k):return dt([[C(l[i]+k,k+i-j) for j in range(len(l))] for i in range(len(l))])
def realrooted(l):
    n=sum(l);w=[om(l,k) for k in range(n+1)];N=[sum((-1)**j*comb(n+1,j)*w[i-j] for j in range(i+1)) for i in range(n+1)]
    p=sp.Poly(N[::-1],t);return p.count_roots()==p.degree() and sp.gcd(p,p.diff()).degree()==0

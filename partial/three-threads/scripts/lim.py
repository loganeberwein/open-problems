import sympy as sp,itertools
from pat import Gnum
u,l=sp.symbols('u l')
def lim(d):
    # G(l*u; l+d) leading in l : interpolate coefficients c_k(l) l^k
    L=sp.symbols('L');M=sp.symbols('M')
    r=4
    A=sp.Matrix(4,4,lambda i,j: sp.prod([M+(i+1)-t for t in range(1,j+1)])*sp.prod([L+d[i]-(i+1)+q for q in range(j+2,5)]))
    G=sp.Poly(sp.expand(A.det(method='berkowitz')),M,L);D=G.total_degree()
    return D,sp.factor(sum(c*u**a for (a,b),c in G.terms() if a+b==D)),D
for d in [(0,0,0,0),(1,0,0,0),(1,1,0,0),(1,1,1,0),(2,1,0,0),(1,1,2-2,0),(2,1,1,0),(3,2,1,0),(2,2,1,0),(4,2,1,0),(6,4,2,0),(9,6,3,0),(5,0,0,0),(5,5,0,0),(5,5,5,0),(30,20,10,0)]:
    D,g,_=lim(d);p=sp.Poly(sp.expand(g),u)
    # basis (-u)^... : g=sum b_a u^a (1+u)^(6-a)
    q=[sp.Poly(sp.expand(sum(p.coeff_monomial(u**k)*u**k*(1-u)**(D-k) for k in range(D+1))),u).coeff_monomial(u**a) for a in range(D+1)]
    print(d,D,g,'| basis u^a(1+u)^(D-a):',q,'zeros',[(str(f),k,[sp.N(z,4) for z in sp.Poly(f,u).nroots(n=20)]) for f,k in sp.factor_list(g)[1]])

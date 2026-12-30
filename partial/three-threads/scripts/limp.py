import sympy as sp,itertools,numpy as np
from scipy.optimize import linprog
u=sp.symbols('u');x=sp.symbols('x1:5')
# b_a(d): coefficients in basis u^a(1+u)^(6-a) as polynomials in d
M,L=sp.symbols('M L');d=sp.symbols('d1:5')
A=sp.Matrix(4,4,lambda i,j: sp.prod([M+(i+1)-t for t in range(1,j+1)])*sp.prod([L+d[i]-(i+1)+q for q in range(j+2,5)]))
G=sp.Poly(sp.expand(A.det(method='berkowitz')),M,L)
c=[sp.Integer(0)]*7
for (a,b),co in G.terms():
    if a+b>6: assert sp.expand(co)==0
    if a+b==6:c[a]+=co
P=sum(c[k]*u**k*(1-u)**(6-k) for k in range(7));P=sp.Poly(sp.expand(P),u)
b=[sp.factor(P.coeff_monomial(u**a)) for a in range(7)]
if __name__=="__main__":
    for a in range(7):print('b%d ='%a,b[a])
import pickle;pickle.dump(b,open('blim.pkl','wb'))
fb=sp.lambdify(d,b)
def feas(dv,p):
    # variable s=u/(1+u) in (0..): g=(1+u)^6 sum b_a s^a ; u+p -> s(1-p)+p ; terms s^i (s+q)^k , j=6-i-k<=4,i<=4, q=p/(1-p)
    q=p/(1-p);B=np.array([float(v) for v in fb(*dv)]);cols=[]
    for i in range(5):
        for k in range(7-i):
            if 6-i-k<=4:
                pl=np.zeros(7);r=np.poly([-q]*k)[::-1] if k else np.array([1.]);pl[i:i+len(r)]=r;cols.append(pl/pl.max())
    S=np.array([q**a for a in range(7)]);Aq=np.array(cols).T*S[:,None];Bq=B*S;Aq=Aq/Aq.max(0)
    r=linprog(np.zeros(Aq.shape[1]),A_eq=Aq/Bq.max(),b_eq=Bq/Bq.max(),method='highs');return r.status==0
if __name__=="__main__":
    bad=[];n=0
    for g in itertools.product([1,2,3,5,10,40],repeat=3):
        dv=(sum(g),g[1]+g[2],g[2],0);n+=1
        ps=[p for p in 1/np.r_[np.linspace(1.05,6,60),np.geomspace(6.2,200,60)] if feas(dv,p)]
        if not ps:bad.append(g)
        elif max(g)<=3 or g in((40,1,1),(1,40,1),(1,1,40),(10,1,10)):print(g,'p in [%.3f,%.3f]'%(min(ps),max(ps)),'1/p-1 in [%.2f,%.2f]'%(1/max(ps)-1,1/min(ps)-1))
    print(n,'bad',bad)

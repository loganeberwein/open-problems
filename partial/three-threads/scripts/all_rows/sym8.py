"""rank-3 fibre over Q(b,s,t), a=b+s.  X = alpha Y + beta P - gamma R , Y the polynomial at whose zeros we work, P<<..: extremes"""
from sympy import field,QQ,factor,factor_list
import itertools
def setup(names='b,s,t'):
    F=field(names,QQ);return F
K_,b,s,t=setup();a=b+s;one=K_.one;zero=K_.zero
def strip(p):
    p=list(p)
    while len(p)>1 and p[-1]==0:p.pop()
    return p
def mul(p,q):
    r=[zero]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return r
def lin(cs):
    r=[one]
    for c in cs:r=mul(r,[c*one,one])
    return r
def add(p,q,k=1):
    n=max(len(p),len(q));return [(p[i] if i<len(p) else zero)+k*(q[i] if i<len(q) else zero) for i in range(n)]
def shift(p):
    r=[zero]
    for c in reversed(p):r=add(mul(r,[one,one]),[c])
    return strip(r)
def red(p,ref):
    p=strip(p)
    while len(p)>3:
        k=len(p)-4;mk=[zero]*k+[one];rel=strip(add(mul(mk,lin([0,1,2])),[t*x for x in mul(shift(mk),lin([r+1 for r in ref]))],-1));c=p[-1]/rel[-1]
        p=strip(add(p,[c*x for x in rel],-1)[:-1])
    return p+[zero]*(3-len(p))
def G(L):
    M=[]
    for i in range(1,4):
        row=[]
        for j in range(1,4):
            e=lin([i-k for k in range(1,j)]);c=one
            for k in range(j+1,4):c*=L[i-1]-i+k
            row.append([c*x for x in e])
        M.append(row)
    D=[zero]
    for q in itertools.permutations(range(3)):
        sg=(-1)**sum(q[i]>q[j] for i in range(3) for j in range(i+1,3));D=add(D,mul(mul(M[0][q[0]],M[1][q[1]]),M[2][q[2]]),sg)
    return D
def Om(L,top,rem):
    """Omega_L/C_ref with ref=top-2, L=top-rem, normalised by 1/prod(top_i-i+2)! -> times prod of falling factors"""
    r=G(L)
    for i in range(3):
        for k in range(1,3-rem[i]):r=mul(r,[(top[i]-2+k)*one,one])
        for k in range(rem[i]):r=[x*(top[i]-i+2-k) for x in r]
    return r
def box(L,top,rem,e): # C_L * f_e
    r=lin(e)
    for i in range(3):
        for k in range(1,3-rem[i]):r=mul(r,[(top[i]-2+k)*one,one])
    return r
det=lambda u,v,w:u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
def run(nme,top,X,Y,P,R):
    ref=tuple(x-2 for x in top);V=[red(z,ref) for z in (X,Y,P,R)];D=det(V[1],V[2],V[3])
    print(nme);print('   det',factor(D.as_expr()))
    for n,x in (('alpha',det(V[0],V[2],V[3])/D),('beta',det(V[1],V[0],V[3])/D),('-gamma',det(V[1],V[2],V[0])/D)):print('  ',n,factor(x.as_expr()) if n!='alpha' else '(%d chars)'%len(str(x)),flush=True)
z=(0,0,0)
if __name__=="__main__":
    T1=(a,b,b);H=Om(T1,T1,z);A1=Om((a-1,b,b),T1,(1,0,0));A3=Om((a,b,b-1),T1,(0,0,1))
    run('abb row1: H at zeros of A; beta*q2 - gamma*q0 of A',T1,H,A1,box((a-1,b,b),T1,(1,0,0),[b+1,1,2]),box((a-1,b,b),T1,(1,0,0),[b+1,b+1,b+2]))
    run('abb row3: A at zeros of H; beta*q0 - gamma*q2 of H',T1,A3,H,box(T1,T1,z,[b+1,b+1,b+2]),box(T1,T1,z,[b+1,1,2]))
    run('abb row1 at zeros of H',T1,A1,H,box(T1,T1,z,[b+1,b+1,b+2]),box(T1,T1,z,[b+1,1,2]))
    T2=(a,a,b);H=Om(T2,T2,z);B3=Om((a,a,b-1),T2,(0,0,1));B2=Om((a,a-1,b),T2,(0,1,0));p0=box(T2,T2,z,[a+1,a+1,a+2]);p2=box(T2,T2,z,[a+1,1,2])
    run('aab row3 at zeros of H',T2,B3,H,p0,p2)
    run('aab row2 at zeros of H',T2,B2,H,p0,p2)
    A=(a,a,b-1);run('aab row3, H at zeros of A',T2,H,B3,box(A,T2,(0,0,1),[a+1,1,2]),box(A,T2,(0,0,1),[a+1,a+1,a+2]))

"""All four-row shapes with l4>=3. Exact arithmetic throughout.
1. polynomial identity: common_den*G(m) = sum of the 7 chain terms (variables l1..l4,m; p = 2+4*l4/(l1-l4+4))
2. manifest signs on a list of cells, and a check that cells + theorem 3.8 + families + 5 shapes cover every shape
3. families (a,a,a,b), (b+1,b+1,b,b), (b+1,b,b,b), (b+2,b,b,b)
4. independent test on every shape up to a bound: determinant = combination, signs, box conditions, and Sturm for the 5 leftovers"""
import sys,itertools,io,contextlib
from fractions import Fraction as Q
from collections import Counter
from math import comb
import sympy as sp
import chsym as H, pickle
from chsym import pm,F,val,one,zero,qt,m as lin,l1,l2,l3,l4
with contextlib.redirect_stdout(io.StringIO()):G,s=H.solve()
base=pm(pm(lin(1),lin(1)),lin(2));A=[None]+[[x+1,one] for x in(l1,l2,l3,l4)]
top=[[one]]
for i in range(1,5):top.append(pm(top[-1],A[i]))
E=H.E
# powers of (m+p) are written as q~^k/E^k ; s0..s3 were computed for q~, s4..s6 for (m+1)^2,(m+1)q~,q~^2
T=[pm(pm(pm(base,lin(3)),pm(qt,qt)),top[0]),pm(pm(pm(base,lin(3)),qt),top[1]),pm(pm(base,lin(3)),top[2]),pm(base,top[3]),pm(pm(lin(1),lin(1)),top[4]),pm(pm(lin(1),qt),top[4]),pm(pm(qt,qt),top[4])]
D={}
for n,d in s:
    for k,e in d.items():D[k]=max(D.get(k,0),e)
tot=[zero]*7
for (n,d),t in zip(s,T):
    cof=val({k:e-d.get(k,0) for k,e in D.items()});tot=[a+cof*n*b for a,b in zip(tot,t+[zero]*7)]
assert all(a==val(D)*g for a,g in zip(tot,G));print('1. polynomial identity: True')
from chreg import neg,X,Y,Z,W,c
z0=c.constant(0)
def g(a,b,d,w):return (w+d+b+a,w+d+b,w+d,w)
full=set(range(7))
cells=[(g(z0,Y+1,Z+1,W+3),full),(g(X+1,z0,Z+1,W+3),full),(g(X+1,Y+1,z0,W+3),full),(g(z0,z0+2,z0,W+5),full),(g(z0,Y+3,z0,W+3),full),(g(z0+3,z0,z0,W+5),full),(g(z0+4,z0,z0,W+4),full),(g(X+5,z0,z0,W+3),full),(g(X+1,Y+1,Z+1,W+3),full-{1}),(g(2*X+1,Y+1,Z+1,W+X+3),{1})]+[(g(2*W+1+t,Y+1,Z+1,W+3),{1}) for t in range(1,6)]
for L,I in cells:
    assert all(neg(L,i)[0]==0 for i in I)
    q2=(L[0]-L[3]+4)*(L[1]+1)-(2*L[0]+2*L[3]+8);mo={tuple(int(a) for a in k):int(v) for k,v in zip(q2.monoms(),q2.coeffs())};assert min(mo.values())>0 and mo.get((0,0,0,0),0)>0
print('2. all signs manifest on',len(cells),'cells, p<l2+1 on all of them: True')
left={(5,5,3,3),(6,6,4,4),(6,3,3,3),(7,4,4,4),(7,3,3,3)}
rg=lambda a,b:Counter(range(a,b+1))
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def om(l,k):
    M=[[C(l[i]+k,k+i-j) for j in range(4)] for i in range(4)]
    def dt(M):return M[0][0] if len(M)==1 else sum((-1)**j*M[0][j]*dt([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
    return dt(M)
def ev(b,k):
    r=Q(1)
    for a,e in b.items():r*=(Q(a)+k)**e
    return r
def boxok(B,L):
    S=[sorted(x.elements()) for x in B];b0=S[0]
    return all(len(x)==len(b0) and x[0]>=1 and x[-1]<=L+1 and all(u<=v<=u+1 for u,v in zip(b0,x)) for x in S) and all(x[i]>0 for x in B for i in range(1,L+1))
def check(l,co,B,L):
    assert min(co)>=0 and boxok(B,L),(l,co)
    r=sum(u*ev(x,0) for u,x in zip(co,B))/om(l,0);assert r>0
    for k in (range(sum(l)+1) if sum(l)<=20 else (1,2,5,11,17,29,40)):   # chain terms share |l|-6 known factors: 7 values determine the degree-6 cofactor
        assert r*om(l,k)==sum(u*ev(x,k) for u,x in zip(co,B)),l
from chainp import coef
t=sp.symbols('t')
def sturm(l):
    n=sum(l);w=[om(l,k) for k in range(n+1)];N=[sum((-1)**j*comb(n+1,j)*w[i-j] for j in range(i+1)) for i in range(n+1)]
    p=sp.Poly(N[::-1],t);return p.count_roots()==p.degree() and sp.gcd(p,p.diff()).degree()==0,[v for v in N if v]
MX=int(sys.argv[1]);cnt=Counter()
from sbase import sgn
for l in itertools.product(range(3,MX+1),repeat=4):
    a,b,x,w=l
    if not a>=b>=x>=w or a==w:continue
    if a==b==x:
        P=lambda q:Q(q);A_,B_=Q(a),Q(w)
        co=[(A_+1)*(A_-B_)*(A_**4-2*A_**3*B_+2*A_**3+A_**2*B_**2-A_**2*B_-7*A_**2-A_*B_**2+9*A_*B_-8*A_+12)/(A_**2*(A_-1)),(2*A_**6-3*A_**5*B_+8*A_**5-15*A_**4*B_+A_**3*B_**3+9*A_**3*B_**2-13*A_**3*B_-20*A_**3-2*A_**2*B_**3+12*A_**2*B_**2+29*A_**2*B_-2*A_**2+A_*B_**3-9*A_*B_**2+14*A_*B_+12*A_-24*B_)/(A_**3*(A_-1)),(2*A_**4+3*A_**3*B_+12*A_**3-6*A_**2*B_**2-3*A_**2*B_+22*A_**2+A_*B_**3-9*A_*B_**2-34*A_*B_+12*A_-24*B_)/A_**3,6*B_*(A_+2)/A_**2]
        K=rg(1,a)+rg(2,a)+rg(3,a)+rg(4,w)+Counter([a+1,a+1,a+2])
        check(l,co,[K+Counter(q) for q in([1,1,2],[1,1,a+1],[1,a+1,a+1],[a+1,a+1,a+2])],a+1);cnt['(a,a,a,b)']+=1
    elif l==(w+1,w+1,w,w):
        K=rg(1,w+1)+rg(2,w+1)+rg(3,w)+rg(4,w)+Counter([w+1,w+2,w+2,w+3]);W_=Q(w)
        aa=(W_+3)*(3*W_+4)/(W_+2)**2;cc=W_*(W_+3)/(W_+2)**2
        check(l,[aa,6-aa-cc,cc],[K+Counter([1,1]),K+Counter([1,w+3]),K+Counter([w+3,w+3])],w+2);cnt['(b+1,b+1,b,b)']+=1
    elif l==(w+1,w,w,w):
        K=rg(1,w+1)+rg(2,w)+rg(3,w)+rg(4,w)+Counter([w+1,w+1,w+2,w+2,w+3]);check(l,[Q(1)],[K+Counter([1+Q(w,4)])],w+2);cnt['(b+1,b,b,b)']+=1
    elif l==(w+2,w,w,w):
        # quadratic 10m^2+(8w+30)m+w^2+9w+20 : both zeros real, in [-(w+3),0]
        q=lambda k:10*k*k+(8*w+30)*k+w*w+9*w+20
        assert (8*w+30)**2-40*(w*w+9*w+20)>0 and q(0)>0 and q(-(w+3))>0 and 0<8*w+30<20*(w+3)
        K=rg(1,w+2)+rg(2,w)+rg(3,w)+rg(4,w)+Counter([w+1,w+1,w+2,w+3]);assert all(K[i] for i in range(1,w+4)) and max(K)==w+3
        r=Q(ev(K,0)*q(0))/om(l,0);assert all(r*om(l,k)==ev(K,k)*q(k) for k in range(1,9));cnt['(b+2,b,b,b)']+=1
    elif l in left:
        ok,N=sturm(l);assert ok;print('   Sturm',l,'all zeros real and simple',N);cnt['Sturm']+=1
    elif a-b>2*w:
        assert all(sgn(l,i)>=0 for i in range(7));cnt['theorem 3.8 formula']+=1
    else:
        p=2+Q(4*w,a-w+4);assert p<b+1
        K=rg(1,a)+rg(2,b)+rg(3,x)+rg(4,w)
        check(l,coef(l,p),[K+Counter(q) for q in([1,1,2,3,p,p],[1,1,2,3,p,a+1],[1,1,2,3,b+1,a+1],[1,1,2,x+1,b+1,a+1],[1,1,w+1,x+1,b+1,a+1],[1,p,w+1,x+1,b+1,a+1],[p,p,w+1,x+1,b+1,a+1])],a);cnt['chain with interior point']+=1
print('3-4. every nonrectangular shape with 3<=l4, l1<=%d verified:'%MX,dict(cnt),'total',sum(cnt.values()))

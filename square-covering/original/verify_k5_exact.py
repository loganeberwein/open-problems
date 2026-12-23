"""Exact verification (integers only) that S(26)=5, from a weighted point set on the lattice (1/6)Z^2 in [0,5]^2.
Claim checked: every OPEN unit square contains points of total weight <= W, while the total weight exceeds 26*W.
Point (X,Y) means (X/m, Y/m).  Angle theta is given by t=tan(theta/2)=p/q, so (cos,sin)=((q^2-p^2),2pq)/(q^2+p^2).
Why finitely many angles suffice: a set of points lies in some open unit square of tilt theta iff all pairwise differences d
satisfy |d.e|<1 and |d.e'|<1.  This relation changes only at the critical angles d.e=1, d in (1/m)Z^2; at a critical angle
it is contained in the relation on either side.  So one sample inside each gap between critical angles is enough.
By the symmetry of the weights, theta in [0, pi/4] is enough."""
import json,sys
from fractions import Fraction
from mpmath import mp,mpf,sqrt
mp.dps=60
C=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'cert_k5.json'));K,m,W=C['K'],C['m'],C['W'];P=[tuple(p) for p in C['points']]
wt={(x,y):w for x,y,w in P}
assert len(wt)==len(P) and all(isinstance(v,int) and v>=0 for p in P for v in p) and all(x<=K*m and y<=K*m for x,y,_ in P)
for (x,y),w in wt.items(): assert wt.get((y,x))==w and wt.get((K*m-x,y))==w     # full dihedral symmetry
# critical values of t: (m+i)t^2-2jt+(m-i)=0 for integer (i,j), m^2<=i^2+j^2<=2m^2
roots=[]
for i in range(-2*m,2*m+1):
    for j in range(-2*m,2*m+1):
        D=i*i+j*j-m*m
        if D<0 or D>m*m: continue
        if m+i==0:
            if j: roots.append(mpf(m-i)/(2*j))
        else: roots+=[(j+e*sqrt(mpf(D)))/(m+i) for e in(1,-1)]
top=sqrt(mpf(2))-1
roots=sorted([r for r in roots if mpf(10)**-40<r<top-mpf(10)**-40]+[mpf(0),top]);crit=[roots[0]]
for r in roots[1:]:
    if r-crit[-1]>mpf(10)**-40: crit.append(r)
assert min(b-a for a,b in zip(crit,crit[1:]))>mpf(10)**-8     # equal roots coincide; distinct ones are far apart
S=[Fraction(*s) for s in C['samples']]
assert len(S)==len(crit)-1 and all(a<mpf(s.numerator)/s.denominator<b for a,b,s in zip(crit,crit[1:],S))
worst=0
for s in S:
    p,q=s.numerator,s.denominator;c,d,N=q*q-p*p,2*p*q,m*(q*q+p*p)
    A=sorted((-d*x+c*y,c*x+d*y,w) for x,y,w in P)                 # (V,U,w)
    for u0 in {a[1] for a in A}:
        st=[(v,w) for v,u,w in A if u0<=u<u0+N];h=0;sm=0
        for v0,w0 in st:
            while h<len(st) and st[h][0]<v0+N: sm+=st[h][1];h+=1
            worst=max(worst,sm);sm-=w0
T=sum(w for *_,w in P)
print('angles',len(S),' points',len(P),' max weight in an open unit square',worst,'<=',W,' total',T,' total/W =',T/W)
assert worst<=W and T>(K*K+1)*W
print(f'VERIFIED: {K*K+1} unit squares cannot cover a square of side > {K}')

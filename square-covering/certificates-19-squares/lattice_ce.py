# exact rational check of a side configuration.  Bottom side of [0,L]^2.  Region R = {y <= x, y <= L-x}.
from fractions import Fraction as F
import sys
def clip(P,a,b,c):  # keep a x + b y <= c
    out=[]
    for i in range(len(P)):
        p,q=P[i],P[(i+1)%len(P)]
        fp=a*p[0]+b*p[1]-c; fq=a*q[0]+b*q[1]-c
        if fp<=0: out.append(p)
        if (fp<0<fq) or (fq<0<fp):
            t=fp/(fp-fq); out.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
    return out
def area(P):
    return sum(P[i][0]*P[(i+1)%len(P)][1]-P[(i+1)%len(P)][0]*P[i][1] for i in range(len(P)))/2 if len(P)>2 else F(0)
def sq(x,y,t):  # lowest-left vertex (x,y), tilt with half-angle tangent t
    c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
    return [(x,y),(x+c,y+s),(x+c-s,y+s+c),(x-s,y+c)]
def halfs(P):
    return [(P[(i+1)%4][1]-P[i][1], -(P[(i+1)%4][0]-P[i][0]), (P[(i+1)%4][1]-P[i][1])*P[i][0]-(P[(i+1)%4][0]-P[i][0])*P[i][1]) for i in range(4)]
def inter(P,Q):
    for h in halfs(Q): P=clip(P,*h)
    return P
def minus(polys,Q):  # convex pieces of (union of disjoint convex polys) minus Q
    out=[]
    for P in polys:
        for (a,b,c) in halfs(Q):
            out_=clip(P,-a,-b,-c)
            if len(out_)>2 and area(out_)>0: out.append(out_)
            P=clip(P,a,b,c)
            if len(P)<3: break
    return out
def evaluate(L,squares,A,B,mu):
    big=F(50)
    R=lambda P: clip(clip(P,F(-1),F(1),F(0)),F(1),F(1),L)
    tot=sum(area(R(P)) for P in squares)
    tri=[(F(0),F(0)),(L,F(0)),(L/2,L/2)]
    rest=[tri]
    for Q in squares: rest=minus(rest,Q)
    unc=sum(area(P) for P in rest)
    w=tot-area(tri)
    # reaches
    def reach(P,p,d):   # largest r with p + r d in P
        r=None
        for a,b,c in halfs(P):
            k=a*d[0]+b*d[1]; v=c-a*p[0]-b*p[1]
            assert v>=0
            if k>0: r=v/k if r is None else min(r,v/k)
        return r
    aA,a1=reach(A,(F(0),F(0)),(1,0)),reach(A,(F(0),F(0)),(0,1))
    aB,b1=reach(B,(L,F(0)),(-1,0)),reach(B,(L,F(0)),(0,1))
    return w,unc,(aA,a1,aB,b1),w+mu*(aA+aB-a1-b1)
if __name__=='__main__':
    L=F(401,100); mu=F(2,5)
    best=None
    for den in range(200,260):
        t=F(10,den)   # tan(theta/2)
        c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
        A=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
        # S1: bottom right vertex at height 0; left side crosses y=0 at x=1
        # lowest vertex (x,-s): left side goes (-s,c): crosses y=0 at x - s*s/c = 1
        x=1+s*s/c; y=-s
        P=[(x,y),(x+c,y+s)]
        lat=lambda i,j: sq(x+i*c-j*s,y+i*s+j*c,t)
        # neighbours in the row must also reach below: shift each next one along its left side by s (down)
        def pos(i,j):
            # slide column i down along (-s,c) by i*s/c ... so that its lowest vertex is again at height -s
            k=i*s/c
            return sq(x+i*c-j*s+k*s, y+i*s+j*c-k*c, t)
        S=[A,pos(0,0),pos(1,0),pos(2,0),pos(0,1),pos(1,1),pos(2,1),pos(0,2),pos(1,2)]
        try: r=evaluate(L,S,A,S[3],mu)
        except AssertionError: continue
        if r[1]==0 and (best is None or r[3]<best[0]): best=(r[3],den,r,S)
    print("least Phi (mu = 0.4, L = 4.01), denominator of t = 10/den, reaches, waste, uncovered area:"); print(best and (float(best[0]),best[1],[float(v) for v in best[2][2]],'w',float(best[2][0]),'uncovered',best[2][1]))

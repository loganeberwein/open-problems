"""Side inequality for 0 < tan(theta/2) <= 1/64: reduction to a finite list of polynomial inequalities, exact rationals.
Variables (p, d, t).  Every polynomial must be <= 0 on its box; certificate = Bernstein coefficients <= 0."""
from fractions import Fraction as Q
from math import comb
import itertools,json,sys
L=[l.split() for l in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'measure.txt'))];W,_,H=map(int,L[0]);lam,_,_,al,bn,bf=[[int(x) for x in l] for l in L[1:7]]
import os
TT=Q(os.environ.get('TT','1/64'))
z=lambda v,i:Q(v[i],W) if 0<=i<len(v) else Q(0)
B=lambda j:(z(bn,j)+z(bf,j))/2
hi=lambda j:max(z(bn,j),z(bf,j)); lo=lambda j:min(z(bn,j),z(bf,j))
g=lambda j:Q(0) if j<0 or j>H else (Q(1) if j==H else z(al,j))-(z(al,j-1) if j else 0)
LL=lambda j:sum((z(lam,i) for i in range(0,max(0,min(j,H)))),Q(0))/4
l=lambda j:z(lam,j)
# polynomials: dict (i,j,k)->coef for p^i d^j t^k
class P(dict):
    def __add__(a,b):
        b=b if isinstance(b,P) else P({(0,0,0):Q(b)});r=P(a)
        for k,v in b.items():r[k]=r.get(k,0)+v
        return r
    __radd__=__add__
    def __mul__(a,b):
        if not isinstance(b,P):return P({k:v*b for k,v in a.items()})
        r=P()
        for k,v in a.items():
            for m,u in b.items():
                n=(k[0]+m[0],k[1]+m[1],k[2]+m[2]);r[n]=r.get(n,0)+v*u
        return r
    __rmul__=__mul__
    def __neg__(a):return a*Q(-1)
    def __sub__(a,b):return a+(-b if isinstance(b,P) else -b)
    def __rsub__(a,b):return (-a)+b
QV='q'
qv=P({(1,0,0):Q(1)});d=P({(0,1,0):Q(1)});t=P({(0,0,1):Q(1)});one=P({(0,0,0):Q(1)})
p=qv-t          # first variable q = p + t, 0 <= p <= 1-t  <=>  t <= q <= 1
si=one+t*t; ik=one-t*t         # sigma = 1+t^2, 1/kappa = 1-t^2
# everything below is multiplied by E = sigma/kappa = (1+t^2)(1-t^2):   X*E
E=si*ik; K=si                  # kappa*E = sigma ; w*E = (2p-1+t)*ik ; sigma*kappa*E = sigma^2
wE=(2*p-one+t)*ik
def bern(f,box):
    # substitute x = a+(b-a)y in each variable, return max Bernstein coefficient
    D=[max([k[i] for k in f] or [0]) for i in range(3)];c={k:v for k,v in f.items()}
    for i,(a,b) in enumerate(box):
        n={}
        for k,v in c.items():
            for m in range(k[i]+1):
                kk=k[:i]+(m,)+k[i+1:];n[kk]=n.get(kk,0)+v*comb(k[i],m)*(b-a)**m*a**(k[i]-m)
        c=n
    for i in range(3):
        n={}
        for k,v in c.items():
            for m in range(k[i],D[i]+1):
                kk=k[:i]+(m,)+k[i+1:];n[kk]=n.get(kk,0)+v*Q(comb(m,k[i]),comb(D[i],k[i]))
        c=n
    return max(c.values()) if c else Q(0)
def kink(j,zE,up):
    """bounds for +-(Lam(j/4 + t*zeta) - Lam(j/4)), times E: list of alternatives, each a list of polynomials (all needed)"""
    a,b=l(j-1),l(j);s=Q(1) if up else Q(-1);A=t*zE*(a*s);Bp=t*zE*(b*s)
    if a==b:return [[A]]
    return [[A,Bp]] if (b>a)==up else [[A],[Bp]]     # max of the two / either one
def vert(b,wE_,pair,j0=None):
    top,bot=b+2,b-2
    if pair:ze1=wE_-K+3*t*K;ze2=wE_+K-3*t*K
    else:ze1=wE_+2*d*K+t*K;ze2=wE_+2*d*K-t*K
    base=(LL(top)-LL(bot))*E
    if pair:base=base+t*E*max(l(j) for j in range(b-3,b+3) if j0 is None or j in j0)
    return [[base+x+y for x in X for y in Y] for X in kink(top,ze1,True) for Y in kink(bot,ze2,False)]
def near(b,pair,j0):
    S=sum((B(b+i) for i in(-1,0,1)),Q(0))*E+2*t*t*K*sum(hi(b+i) for i in(-1,0,1))
    lp=p*si*si;lm=(one-t-p)*si*si        # lengths of the top and bottom row pieces, times E
    top,bot=b+2,b-2;ht,hb=hi(top),hi(bot)
    R=[('density',[lp*ht+lm*hb]),('full-bottom',[lp*ht+E*(B(bot)-lo(bot))+lm*lo(bot)]),('full-top',[lm*hb+E*(B(top)-lo(top))+lp*lo(top)])]
    R.append(('union',[E*((max(z(bn,bot),z(bn,top))+max(z(bf,bot),z(bf,top)))/2)+t*E*max(min(z(bn,bot),z(bn,top)),min(z(bf,bot),z(bf,top)),min(z(bn,bot),z(bf,top)) *0)]))
    if z(bn,bot)==0:
        aE=(-d-Q(1,2))*E+t*K+2*t*t*wE-t*t*K if not pair else None
        # a = -d-1/2 + t*kappa*(1+2tw-t):  t^2*2*w*kappa has a further kappa; bound 2 t^2 w kappa*E = 2t^2*(2p-1+t) (sigma cancels)
        if not pair:aE=(-d-Q(1,2))*E+t*K-t*t*K+2*t*t*(2*p-one+t)
        else:aE=None
        if not pair:
            q=Q(1,4)*E;opts=[P(),-aE-q,aE+lm-q,lm-2*q]
            R.append(('zone',[lp*ht+o*hb for o in opts]))
        else:
            # d = 1/2+delta, |delta|<=t, so modulo 1 the start is a = -delta + t*kappa*(1+2tw-t) <= t + t*kappa*(1+t), and a >= -1/4
            q=Q(1,4)*E;R.append(('zone',[lp*ht,lp*ht+(t*E+t*K+t*t*K+lm-q)*hb]))
    ar=sum((g(j) for j in range(0,b-2)),Q(0))*E
    for i in(-1,0,1):ar=ar+g(b+i)*(Q(1,2)*E-Q(i,4)*si*si+t*(2*p-one+t)*si)      # t*w*sigma*kappa*E = t*(2p-1+t)*sigma
    ar=ar+g(top)*t*p*p*K+g(bot)*(E-t*(one-t-p)*(one-t-p)*K)
    return [(n,[S+ar+r+v-E for r in rr for v in V]) for n,rr in R for V in vert(b,wE,pair,j0)]
def mid(b,pair):
    """y = b/4+eta; affine in eta, so only the two ends eta = h and eta = 1/4-h, h = t(1-t)/sigma, matter"""
    out=[]
    for end in(0,1):
        S=sum((B(b+i) for i in(-1,0,1,2)),Q(0))*E+2*t*t*K*sum(hi(b+i) for i in(-1,0,1,2))
        etE=t*(one-t)*ik if end==0 else Q(1,4)*E-t*(one-t)*ik         # eta*E
        eskE=t*(one-t)*si if end==0 else Q(1,4)*si*si-t*(one-t)*si    # eta*sigma*kappa*E
        ar=sum((g(j) for j in range(0,b-1)),Q(0))*E+t*t*t*K*g(b+2)
        for i in(-1,0,1,2):ar=ar+g(b+i)*(Q(1,2)*E-Q(i,4)*si*si+eskE)
        if pair:z1=-K+3*t*K;z2=K-3*t*K
        else:z1=2*d*K+t*K;z2=2*d*K-t*K
        V=(LL(b+2)-LL(b-2))*E+(etE+t*z1)*l(b+2)-(etE+t*z2)*l(b-2)
        cr=max(0,l(b+2)-l(b+1))+max(0,l(b+3)-l(b+2))+max(0,l(b-3)-l(b-2))+max(0,l(b-2)-l(b-1))
        V=V+Q(21,10)*t*t*E*cr
        if pair:V=V+t*E*max(l(j) for j in range(b-2,b+3))
        out.append(('eta=h' if end==0 else 'eta=1/4-h',S+ar+V-E))
    return out
def dsub(f,x,corr):
    # f affine in d; value at d = x (corr=0) or x + corr*t(1-t)/sigma, times sigma
    f0=P({k:v for k,v in f.items() if k[1]==0});f1=P({(k[0],0,k[2]):v for k,v in f.items() if k[1]==1})
    return (f0+f1*x)*si+(t*(one-t)*corr)*f1
def dends(f,box,pair):
    if pair:return [f]
    a,b=box[1];return [dsub(f,a,1 if a==Q(-1,2) else 0),dsub(f,b,-1 if b==Q(1,2) else 0)]
certs=[];bad=[]
def rec(b,pair,box,dep):
    j0=None
    if pair:
        if box[0][1]<=Q(1,2):j0=set(range(b-3,b+2))
        elif box[0][0]>=Q(1,2)+TT/2:j0=set(range(b-2,b+3))
    for n,(nm,fs) in enumerate(near(b,pair,j0)):
        if all(bern(h,box)<=0 for f in fs for h in dends(f,box,pair)):
            certs.append(dict(kind='near',b=b,pair=pair,box=[[str(x) for x in e] for e in box],rows=nm,opt=n,count=len(fs)));return
    if dep==0:bad.append((b,pair,box));return
    k=max(range(3 if not pair else 3),key=lambda i:(box[i][1]-box[i][0])*(1 if i==0 else 1 if (i==1 and not pair) else 0 if i==1 else 20))
    m=(box[k][0]+box[k][1])/2
    if pair and k==0 and box[0]==(Q(0),Q(1)):m=Q(1,2)+TT/2
    for e in((box[k][0],m),(m,box[k][1])):
        nb=list(box);nb[k]=e;rec(b,pair,nb,dep-1)
if __name__=='__main__':
    for b in range(-3,14):
        for pair in(False,True):
            n0=len(certs);rec(b,pair,[(Q(0),Q(1)),(Q(-1,2),Q(1,2)) if not pair else (Q(0),Q(0)),(Q(0),TT)],16)
            mm=[]
            for nm,f in mid(b,pair):
                v=max(bern(h,[(0,0),(Q(-1,2),Q(1,2)) if not pair else (Q(0),Q(0)),(Q(0),TT)]) for h in dends(f,[0,(Q(-1,2),Q(1,2))],pair));mm.append(float(v))
                certs.append(dict(kind='mid',b=b,pair=pair,end=nm,count=1))
                if v>0:bad.append((b,pair,nm,float(v)))
            print(b,'pair' if pair else 'single','near boxes',len(certs)-n0-2,'mid max',[round(x,6) for x in mm],'bad',len(bad),flush=True)
    print('certificates',len(certs),'polynomials',sum(c['count'] for c in certs),'bad',len(bad),bad[:3]);json.dump(certs,open('tilt0.json','w'))

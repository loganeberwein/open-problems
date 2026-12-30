"""Exact proof that the half-plane side measure gives every open unit square mass <= 1.

Side measure on y>=0: line density lam_i on {x integer, i/4<y<(i+1)/4}, uniform density b_h on the
horizontal lines y=h, and area density 1 for y>H=3/2.  For a square with lowest vertex height y0 and a
vertical line at horizontal offset t from that vertex,
    G = (line masses in the square) - (area of the square below y=H)      must be <= 0.
For fixed angle G is piecewise (linear in (t,y0)) - A(y0); A is convex/linear/concave on three ranges,
so its maximum is at vertices of the line arrangement (tangent lines replace the one concave range).
Part 1 (0<tan(th/2)<=T0): every vertex value is a rational function of tan(th/2); signs are certified
on the whole interval.  Part 2: finitely many rational angles, square enlarged/shrunk by rho so that
the check covers an interval of angles.  Only exact rational arithmetic is used."""
import sys,json,time
from flint import fmpq,fmpq_poly
F=fmpq
class Indef(Exception):pass
def polysign(p,T0):
    """sign of polynomial p on (0,T0], certified; 0 if identically zero"""
    c=p.coeffs()
    k=next((i for i,x in enumerate(c) if x!=0),None)
    if k is None:return 0
    c=c[k:];tail=F(0);pw=F(1)
    for x in c[1:]:
        pw*=T0
        tail+=(x if x>=0 else -x)*pw
    a=c[0] if c[0]>0 else -c[0]
    if a>tail:return 1 if c[0]>0 else -1
    # Bernstein subdivision on [0,T0] of c (nonzero at 0)
    n=len(c)-1;q=[c[i]*T0**i for i in range(n+1)]
    from math import comb
    B=[sum((q[i]*F(comb(j,i),comb(n,i)) for i in range(j+1)),F(0)) for j in range(n+1)]
    st=[(B,0)]
    sg=1 if c[0]>0 else -1
    while st:
        B,d=st.pop()
        if all(x*sg>0 for x in B):continue
        if d>12 or B[0]*sg<=0 or B[-1]*sg<=0:raise Indef()
        L=[B[0]];R=[B[-1]];cur=B
        while len(cur)>1:
            cur=[(u+v)/2 for u,v in zip(cur,cur[1:])];L.append(cur[0]);R.append(cur[-1])
        st+= [(L,d+1),(R[::-1],d+1)]
    return sg
class RF:
    """rational function of tau, denominator kept positive on (0,T0]"""
    __slots__=('n','d')
    T0=F(1,50)
    def __init__(s,n,d=None):
        s.n=n;s.d=d if d is not None else fmpq_poly([1])
    @staticmethod
    def of(x):return x if isinstance(x,RF) else RF(fmpq_poly([F(x)]))
    def norm(s):
        g=s.n.gcd(s.d)
        if g.degree()>0:s.n//=g;s.d//=g
        return s
    def __add__(a,b):
        b=RF.of(b)
        return RF(a.n+b.n,a.d).norm() if a.d==b.d else RF(a.n*b.d+b.n*a.d,a.d*b.d).norm()
    __radd__=__add__
    def __neg__(a):return RF(-a.n,a.d)
    def __sub__(a,b):return a+(-RF.of(b))
    def __rsub__(a,b):return RF.of(b)+(-a)
    def __mul__(a,b):b=RF.of(b);return RF(a.n*b.n,a.d*b.d).norm()
    __rmul__=__mul__
    def __truediv__(a,b):b=RF.of(b);return RF(a.n*b.d,a.d*b.n).norm()
    def __rtruediv__(a,b):return RF.of(b)/a
    def sign(a):return polysign(a.n,RF.T0)*polysign(a.d,RF.T0)
def sg(x):
    if isinstance(x,RF):return x.sign()
    return (x>0)-(x<0)
def lt(a,b):return sg(a-b)<0
def le(a,b):return sg(a-b)<=0
def mn(a,b):return a if le(a,b) else b
def mx(a,b):return b if le(a,b) else a
class Side:
    def __init__(s,lam,b,H):
        s.lam=lam;s.b=b;s.H=H;s.lv=[F(i,4) for i in range(len(lam)+1)]
        s.cum=[F(0)]
        for l in lam:s.cum.append(s.cum[-1]+l/4)
        assert s.cum[-1]+sum(b.values())==H
    def Lam(s,z):
        """integral of lam from 0 to z"""
        for i,L in enumerate(s.lv):
            if le(z,L):
                return F(0)*z if i==0 else (z-L)*s.lam[i-1]+s.cum[i]
        return 0*z+s.cum[-1]
def Gmax(M,c,s,rho,ntan,collect=None):
    """upper bound of G over all positions, for squares of side in between 1/rho and rho; returns list of vertex values' max (for fmpq) or checks all <=0 (RF)"""
    H=M.H;one=F(1);a=rho;sig=1/rho if rho!=1 else rho
    as_,ac=s*a,c*a;T=as_+ac;off=(a-sig)*(c+s)/2;sc=s*c
    ss,scn=s*sig,c*sig;Ts=ss+scn
    sl_l=-1*(c/s);sl_r=s/c          # lo: slope sl_l for t<0, sl_r for t>0
    lo=lambda t:(sl_l*t if sg(t)<=0 else sl_r*t)
    tp=ac-as_                       # top vertex offset
    hi=lambda t:(T+(t-tp)*sl_r if sg(t-tp)<=0 else T+(t-tp)*sl_l)
    def Wid(z):
        if sg(z)<=0 or sg(z-T)>=0:return None
        return mn(mn(z/sc,a/c),(T-z)/sc)
    def Aneg(y0):
        """upper bound of -(area of the inner square below H)"""
        z=H-off-y0
        if sg(z)<=0:return 0*z
        if sg(z-Ts)>=0:return 0*z-sig*sig
        if sg(z-ss)<=0:
            if sg(H-F(1,4)-y0)<=0:return -1*z*z/(2*sc)   # only used at y0=5/4 (vertex), exact there
            best=None
            for zk in tang:
                v=zk*zk/(2*sc)-zk*z/sc
                best=v if best is None else mn(best,v)
            return best
        if sg(z-scn)<=0:return -1*(ss*ss/(2*sc)+(z-ss)*sig/c)
        r=Ts-z
        return r*r/(2*sc)-sig*sig
    ymax=H-F(1,4)
    tang=[];tb=[]
    z0=F(1,4)-off                    # z range [z0, ss] of the concave part that matters
    if sg(ss-z0)>0:
        tang=[z0+(ss-z0)*F(i,ntan) for i in range(ntan+1)];tb=[(tang[i]+tang[i+1])/2 for i in range(ntan)]
    hor=[]                           # horizontal break lines in y0
    for h in M.b:
        for e in (0*c,as_,ac,T):hor.append(h-e)
    for e in (ss,scn,Ts):hor.append(H-off-e)
    for z in tb:hor.append(H-off-z)
    ylo=-1*T
    hor+= [ylo,ymax+0*c]
    hor=[y for y in hor if le(ylo,y) and le(y,ymax)]
    W=[(h,b) for h,b in M.b.items()]
    def base(y0):
        g=Aneg(y0)
        for h,b in W:
            w=Wid(h-y0)
            if w is not None:g=g+b*w
        return g
    lines=len(M.lam)-1               # top layer carries no line mass
    lv=M.lv[:lines+1]
    cuts=[-1*as_,ac-1,0*c,tp,1-as_]
    for u,v in zip(cuts,cuts[1:]):assert le(u,v),'order of cuts'
    count=0;worst=None
    basec={}
    def check(t,y0,two):
        nonlocal count,worst
        if not(le(ylo,y0) and le(y0,ymax)):return
        g=base(y0)
        g=g+M.Lam(y0+hi(t))-M.Lam(y0+lo(t))
        if two:g=g+M.Lam(y0+hi(t+1))-M.Lam(y0+lo(t+1))
        count+=1
        if isinstance(g,RF):
            if g.sign()>0:raise ValueError('positive vertex value')
        elif worst is None or g>worst[0]:worst=(g,t,y0)
    for k in range(4):
        ta,tb_=cuts[k],cuts[k+1];two=(k==0)
        if sg(tb_-ta)==0:continue
        fs=[]                        # sloped break lines y0=al+be*t on this strip
        mid=(ta+tb_)/2
        def lin(f,shift):
            # linear function on the strip through its slope
            if f=='lo':
                be=sl_l if sg(mid+shift)<=0 else sl_r;v=lo(mid+shift)
            else:
                be=sl_r if sg(mid+shift-tp)<=0 else sl_l;v=hi(mid+shift)
            return v-be*mid,be
        for f in('lo','hi'):
            for sh in((0,1) if two else(0,)):
                al,be=lin(f,sh)
                for L in lv:fs.append((L-al,-1*be,f,sh))
        for t in(ta,tb_):
            for y in hor:check(t,y,two)
            for al,be,_,_ in fs:check(t,al+be*t,two)
        for al,be,_,_ in fs:
            for y in hor:
                t=(y-al)/be
                if lt(ta,t) and lt(t,tb_):check(t,y,two)
        for i in range(len(fs)):
            for j in range(i):
                d=fs[i][1]-fs[j][1]
                if sg(d)==0:continue
                t=(fs[j][0]-fs[i][0])/d
                if lt(ta,t) and lt(t,tb_):check(t,fs[i][0]+fs[i][1]*t,two)
    return count,worst
def side_from(d):
    return Side([F(*x) for x in d['lam']],{F(*h):F(*v) for h,v in d['b']},F(3,2))

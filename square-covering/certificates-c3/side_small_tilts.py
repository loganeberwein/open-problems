"""Side inequality for 0<tan(th/2)<=T0, all positions, exactly: every candidate value of mu-1 is a rational function of tan(th/2)
whose sign is certified on the whole interval (rational arithmetic only)."""
import json,sys,time
from multiprocessing import Pool
from exact_signs import RF,F,sg,Indef
from flint import fmpq_poly
d=json.load(open('measure.json'));W=d['W'];lam=[F(x,W) for x in d['lam']];al=[F(x,W) for x in d['al']]+[F(1)];bn=[F(x,W) for x in d['bn']];bf=[F(x,W) for x in d['bf']]
RF.T0=F(*map(int,sys.argv[1].split('/'))) if len(sys.argv)>1 else F(1,50)
N=5;t=fmpq_poly([0,1]);D=1+t*t;c=RF(1-t*t,D);s=RF(2*t,D);one=RF.of(1);zero=RF.of(0);T=c+s;q=F(1,4)
gm=[al[0]]+[al[k]-al[k-1] for k in range(1,13)];assert all(g>=0 for g in gm)
cum=[F(0)]
for l in lam:cum.append(cum[-1]+l/4)
sc=s*c;ti=1/c;tl=s/c;ct=c/s
def le(a,b):return sg(a-b)<=0
def mn(a,b):return a if le(a,b) else b
def mx(a,b):return b if le(a,b) else a
def Lam(z):
    if sg(z)<=0:return zero
    for i in range(12):
        if le(z,F(i+1,4)):return (z-F(i,4))*lam[i]+cum[i]
    return one*cum[12]
def Fj(j,z):
    r=zero;m=-2
    while not le(z,F(m+1)):m+=1
    f=z-F(m);per=(bn[j]+bf[j])/2;r=one*(per*m)
    if le(f,q):return r+f*bn[j]
    if le(f,3*q):return r+(f-q)*bf[j]+bn[j]*q
    return r+(f-2*q)*bn[j]+bf[j]*2*q
def val(X,Y):
    """mu(Q)-1 for the square with lowest vertex (X,Y) (plus the sagitta of the chords)"""
    g=zero
    for m in range(-1,3):              # vertical line x=m
        dx=F(m)-X
        if sg(dx+s)<=0 or sg(dx-c)>=0:continue
        lo=dx*tl if sg(dx)>=0 else -(dx*ct)
        k=dx-(c-s);hi=T+(k*tl if sg(k)<=0 else -(k*ct))
        g=g+Lam(Y+hi)-Lam(Y+lo)
    for j in range(12):
        if not bn[j] and not bf[j]:continue
        z=F(j,4)-Y
        if sg(z)<=0 or sg(z-T)>=0:continue
        l=-(z*tl) if le(z,c) else (z-c)*ct-s
        r=z*ct if le(z,s) else c-(z-s)*tl
        g=g+Fj(j,X+r)-Fj(j,X+l)
    for k in range(13):
        if not gm[k]:continue
        z=F(k,4)-Y
        if sg(z)<=0:continue
        if sg(z-T)>=0:a=one
        elif le(z,s):a=z*z/(2*sc)-tl*F(1,8*N*N)
        elif le(z,c):a=tl/2+(z-s)*ti
        else:a=one-(T-z)*(T-z)/(2*sc)
        g=g-a*gm[k]
    return g
def inside(p,h,X,Y):
    try:
        u=(p-X)*c+(h-Y)*s
        if sg(u)<0 or sg(u-1)>0:return False
        v=(h-Y)*c-(p-X)*s
        return not(sg(v)<0 or sg(v-1)>0)
    except Indef:return True
top=one*F(11,4);ylo=-T
hor=[F(k,4)-e for k in range(13) for e in(zero,s,c,T)]+[F(k,4)-s*F(i,N) for k in range(13) if gm[k] for i in range(1,N)]+[top,ylo]
def ok(X,Y):
    return sg(X)>=0 and sg(X-1)<=0 and sg(Y-ylo)>=0 and sg(Y-top)<=0
def uniq(L):
    S={}
    for x in L:S[(str(x.n/x.d.leading_coefficient()),str(x.d/x.d.leading_coefficient()))]=x
    return list(S.values())
hor=uniq([one*0+h for h in hor if sg(h-ylo)>=0 and sg(h-top)<=0])
ver=uniq([x for v in(zero,c,c-s,-s) for m in range(-1,3) for x in[F(m)-v+zero] if sg(x)>=0 and sg(x-1)<=0]+[zero,one])
pt=[(F(m)+o,F(j,4)) for m in range(-1,3) for o in(-q,F(0),q) for j in range(12)]
def work(a):
    n=0;mxv=None;out=[]
    def test(X,Y):
        nonlocal n
        if ok(X,Y):
            n+=1;g=val(X,Y)
            if g.sign()>0:raise SystemExit(f'positive value X={X.n}/{X.d} Y={Y.n}/{Y.d} g={g.n}/{g.d}')
    if a<0:
        for X in ver:
            for Y in hor[(-a-1)::16]:test(X,Y)
        return n
    p,h=pt[a]
    for w in(0,1):
        A=c*h-s*p-w;B=c*p+s*h-w
        for Y in hor:
            for X in((c*Y-A)/s,(B-s*Y)/c):
                if inside(p,h,X,Y):test(X,Y)
        for X in ver:
            for Y in((A+s*X)/c,(B-c*X)/s):
                if inside(p,h,X,Y):test(X,Y)
        for r,k in pt:
            if (p-r)*(p-r)+(h-k)*(h-k)>2:continue
            for w2 in(0,1):
                B2=c*r+s*k-w2;X=c*B2-s*A;Y=s*B2+c*A
                if inside(p,h,X,Y) and inside(r,k,X,Y):test(X,Y)
    return n
if __name__=='__main__':
    a=time.time();print('hor',len(hor),'ver',len(ver),'points',len(pt),flush=True)
    with Pool(2) as P:r=P.map(work,list(range(-16,0))+list(range(len(pt))),chunksize=1)
    print('T0',RF.T0,'candidates with certified sign <=0:',sum(r),round(time.time()-a),'s PROVED')

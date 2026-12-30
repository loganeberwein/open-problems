from fractions import Fraction as Q
from math import comb
from flint import fmpq_poly,fmpq,fmpz_poly
import sys,random,time,numpy as np
import cd3
from cd3 import *
def b(n,j):return comb(n,j) if 0<=j<=n else 0
def exact(P,nc,ac,w,ex):
    """coefficients of F[M/e], F[M minus e], exact"""
    pr,u2,t=P;n=len(nc);w=[Q(x).limit_denominator(10**9) if x>1e-6 else Q(float('%.3g'%x)) for x in w];U=[];V=[]
    hi=min([a+m for m,a in ex]+[10**9]);hi=min(hi,min(a+m for m,a in zip(nc,ac))+3)
    for k in range(0,hi+1):
        e0=1
        for m,a in ex:e0*=b(m,k-a)
        A=[b(m,k-a) for m,a in zip(nc,ac)];B=[w[i]*b(nc[i],k-1-ac[i]) for i in range(n)]
        def T(S):
            r=Q(e0)
            for i in range(n):r*=B[i] if i in S else A[i]
            return r
        s=T(())+sum(T((i,)) for i in range(n));U.append(s+sum(T(tuple(q)) for q in u2.tolist()));V.append(s+sum(T(tuple(q)) for q in pr.tolist())+sum(T(tuple(q)) for q in t.tolist()))
    return U,V
def strip(c):
    while c and c[-1]==0:c=c[:-1]
    i=0
    while i<len(c) and c[i]==0:i+=1
    return i,c[i:]
def certify(P,nc,ac,w,ex):
    """returns min relative gap using high precision roots; None if nonreal zeros. uses exact Sturm-like count through isolating roots"""
    U,V=exact(P,nc,ac,w,ex);iu,U=strip(U);iv,V=strip(V)
    if not U or not V:return ('empty',)
    from flint import fmpz_poly,arb,ctx
    ctx.prec=400
    def rts(c):
        import math
        d=math.lcm(*[x.denominator for x in c]);p=fmpz_poly([int(x*d) for x in c]);r=p.complex_roots();out=[]
        for z,m in r:
            if not z.imag.contains(0) :return None
            out+=[z.real]*m
        return sorted(out,key=lambda z:float(-z))
    a,bb=rts(U),rts(V)
    if a is None or bb is None:return ('NONREAL',a is None,bb is None)
    a=[float((-z).log().mid()) if True else 0 for z in a];bb=[float((-z).log().mid()) for z in bb]
    # zeros at 0: multiplicities iu,iv ; full ascending magnitude lists (-inf for zero)
    A=[-9e9]*iu+a;B=[-9e9]*iv+bb;g=9.
    for i in range(max(len(A),len(B)+0)):
        if i<len(A) and i<len(B) and not(A[i]<-1e9 and B[i]<-1e9):g=min(g,A[i]-B[i])
        if i<len(A) and i>=len(B):g=-99
        if i<len(A) and i+1<len(B):g=min(g,B[i+1]-A[i])
    if len(B)>len(A)+1:g=-98
    return ('gap',g)
if __name__=="__main__":
    seed=int(sys.argv[1]);BUD=float(sys.argv[2]);T0=time.time();cd3.BUD=30;n=0;false=0;mn=9
    while time.time()-T0<BUD:
        n+=1;cd3.BUD=min(25,BUD);r=climb(seed*1000+n);g,p,E,nc,ac,w,ex=r[0],r[1],r[2],r[3],r[4],r[5],r[6]
        c=certify(polys(p,E[0],E[1:]),nc,ac,[float(x) for x in w],ex)
        if c[0]=='NONREAL' or(c[0]=='gap' and c[1]<-1e-9):print('VIOLATION',c,r,flush=True);break
        false+=g<-1e-3
    print('seed',seed,'climbs',n,'float alarms not confirmed',false)

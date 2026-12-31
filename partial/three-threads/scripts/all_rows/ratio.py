"""near-rectangles, k=K+1 rows: coordinates of (1-t)N_{l-c} and N_l in the chain q_0..q_K, at rational t; test x_j/h_j decreasing"""
from fractions import Fraction as Q
from fibre import pm,padd,fac,shift,ev
from math import factorial,comb
import itertools,sys,collections
def detpoly(l):
    """G(m)=det[prod_{s<j}(m+i-s) prod_{s>j}(l_i-i+s)] , by evaluation/interpolation"""
    k=len(l);d=k*(k-1)//2
    def at(m):
        M=[]
        for i in range(1,k+1):
            r=[]
            for j in range(1,k+1):
                x=Q(1)
                for s in range(1,j):x*=m+i-s
                for s in range(j+1,k+1):x*=l[i-1]-i+s
                r.append(x)
            M.append(r)
        D=Q(1)
        for c in range(k):
            p=next((r for r in range(c,k) if M[r][c]!=0),None)
            if p is None:return Q(0)
            if p!=c:M[c],M[p]=M[p],M[c];D=-D
            D*=M[c][c]
            for r in range(c+1,k):
                f=M[r][c]/M[c][c]
                if f:M[r]=[x-f*y for x,y in zip(M[r],M[c])]
        return D
    xs=list(range(1,d+2));ys=[at(x) for x in xs];c=ys[:]
    for j in range(1,d+1):
        for i in range(d,j-1,-1):c[i]=(c[i]-c[i-1])/(xs[i]-xs[i-j])
    p=[Q(0)]
    for i in range(d,-1,-1):p=padd(pm(p,[Q(-xs[i]),Q(1)]),[c[i]])
    return p
def red(p,ref,t):
    k=len(ref);p=list(p)
    while len(p)>1 and p[-1]==0:p.pop()
    A=fac(range(k));B=fac([x+1 for x in ref])
    while len(p)>k:
        e=len(p)-1-k;mk=[Q(0)]*e+[Q(1)];rel=padd(pm(mk,A),[t*x for x in pm(shift(mk),B)],-1);c=p[-1]/(1-t);p=padd(p,[c*x for x in rel],-1);p.pop()
        while len(p)>1 and p[-1]==0:p.pop()
    return p+[Q(0)]*(k-len(p))
def solve(cols,v):
    n=len(v);M=[[c[i] for c in cols]+[v[i]] for i in range(n)]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None:return None
        M[c],M[p]=M[p],M[c];f=M[c][c];M[c]=[x/f for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:g=M[r][c];M[r]=[x-g*y for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
def rel(l,top,ref):
    """Omega_l/C_ref, normalised with prod 1/(top_i-i+k)!"""
    k=len(l);r=detpoly(l)
    for i in range(k):
        r=pm(r,fac(range(ref[i]+1,l[i]+1)))
        for x in range(l[i]+1,top[i]+1):r=[y*(x-(i+1)+k) for y in r]
    return r
def F(c,K):return [c+s for s in range(1,K) for _ in range(K-s)]
def chain(c,K):return [list(range(1,j+1))+list(range(c+j+1,c+K+1)) for j in range(K+1)]
def coords(l,r,t,ch,c):
    k=len(l);K=k-1;ref=tuple(x-2 for x in l);A=list(l);A[r]-=1
    ups=[x for u,v in zip(l,ref) for x in range(v+1,u+1)]
    cols=[red(fac(ups+F(c,K)+e),ref,t) for e in ch]
    return solve(cols,red(rel(tuple(A),l,ref),ref,t)),solve(cols,red(rel(l,l,ref),ref,t))
TS=[-Q(1,10**5),-Q(1,1000),-Q(1,100),-Q(1,10),-Q(1,3),-Q(1),-Q(3),-Q(30),-Q(1000)]
if __name__=="__main__":
    for K in (2,3,4,5):
        for nm in ('abb row1','abb last','aab last','aab rowK'):
            R=collections.Counter();ex=None
            for b in (K+2,K+3,K+5):
                for a in (b+K,b+K+1,b+K+3):   # generic: all c_j nonzero
                    l=(a,)+(b,)*K if nm[:3]=='abb' else (a,)*K+(b,);r={'abb row1':0,'abb last':K,'aab last':K,'aab rowK':K-1}[nm];c=b if nm[:3]=='abb' else a
                    for t in TS:
                        o=coords(l,r,t,chain(c,K),c)
                        if o[0] is None:R['sing']+=1;continue
                        x,h=o;q=[u/v for u,v in zip(x,h)];ok=all(q[i]>=q[i+1] for i in range(K));R[ok]+=1
                        if not ok and ex is None:ex=(l,float(t),[round(float(y),4) for y in q])
            print(K+1,'rows',nm,dict(R),ex,flush=True)

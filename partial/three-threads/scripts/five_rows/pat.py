import itertools,random
from fractions import Fraction as Q
import numpy as np
def Gnum(l):
    # polynomial det as list low->high, r=len(l)
    r=len(l)
    def mul(a,b):
        o=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): o[i+j]+=u*v
        return o
    def add(a,b,s=1):
        n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
    E=[[None]*r for _ in range(r)]
    for i in range(r):
        for j in range(r):
            p=[1]
            for t in range(1,j+1): p=mul(p,[i+1-t,1])
            c=1
            for q in range(j+2,r+1): c*=l[i]-(i+1)+q
            E[i][j]=[c*v for v in p]
    from functools import lru_cache
    @lru_cache(None)
    def det(i,cols):
        if i==r: return (1,)
        s=[0]
        for k,j in enumerate(cols): s=add(s,mul(E[i][j],list(det(i+1,cols[:k]+cols[k+1:]))),(-1)**k)
        return tuple(s)
    p=list(det(0,tuple(range(r))))
    while p[-1]==0:p.pop()
    return p
def poly(g):
    p=[Q(1)]
    for a in g: p=[ (p[i-1] if i else 0)+(a*p[i] if i<len(p) else 0) for i in range(len(p)+1)]
    return p
def solve(A,b):
    n=len(b);M=[r[:]+[v] for r,v in zip(A,b)]
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]!=0),None)
        if p is None:return None
        M[c],M[p]=M[p],M[c];iv=1/M[c][c];M[c]=[v*iv for v in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:f=M[i][c];M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return [r[-1] for r in M]
if __name__=="__main__":
    random.seed(1);sh=[]
    for _ in range(120):
        a,b,c=[random.choice([0,0,0,1,2,5,20,100]) for _ in range(3)];l3=a+3;sh.append((l3+b+c,l3+b,l3))
    sh=list(set(sh));keys=list(itertools.product((0,1),repeat=3))
    for los in itertools.product((1,2),(1,2),(1,2,3)):
        for dh in itertools.product((0,1),(0,1),(0,1)):
            alive=[]
            for K in itertools.combinations(keys,4):
                ok=True
                for l in sh:
                    hi=(l[2]+dh[0],l[1]+dh[1],l[0]+dh[2]);P=[poly([Q(hi[i] if S[i] else los[i]) for i in range(3)]) for S in K]
                    s=solve([[P[j][i] for j in range(4)] for i in range(4)],[Q(v) for v in Gnum(l)])
                    if s is None or min(s)<0: ok=False;break
                if ok: alive.append(K)
            if alive: print(los,dh,alive,flush=True)

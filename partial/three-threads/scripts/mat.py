import itertools, random, sys, time
import numpy as np
from flint import fmpz_poly, fmpz
def realrooted(c):
    c=list(c)
    while c and c[-1]==0: c.pop()
    if len(c)<=2: return True
    p=fmpz_poly(c); 
    # exact count via squarefree factors + certified roots
    for f,m in p.factor_squarefree()[1] if hasattr(p,'factor_squarefree') else [(p,1)]:
        for z,mm in f.complex_roots():
            if not z.imag.contains(0): return False
    return True
def rows_from_rank(ind): return ind
def P(ind,d,n,r):
    K=n*r//d
    A=np.zeros((K+1,)*d,dtype=object); A[(0,)*d]=1
    for _ in range(n):
        B=np.zeros_like(A)
        for S in ind:
            src=tuple(slice(0,K) if i in S else slice(None) for i in range(d)); dst=tuple(slice(1,None) if i in S else slice(None) for i in range(d))
            if K==0 and S: continue
            B[dst]=B[dst]+A[src]
        A=B
    return [int(A[(k,)*d]) for k in range(K+1)]
def linear(vecs,q):
    d=len(vecs)
    def rank(M):
        M=[list(v) for v in M]; rk=0
        for c in range(len(M[0]) if M else 0):
            p=next((i for i in range(rk,len(M)) if M[i][c]%q),None)
            if p is None: continue
            M[rk],M[p]=M[p],M[rk]; iv=pow(M[rk][c],-1,q); M[rk]=[x*iv%q for x in M[rk]]
            for i in range(len(M)):
                if i!=rk and M[i][c]%q: f=M[i][c]; M[i]=[(x-f*y)%q for x,y in zip(M[i],M[rk])]
            rk+=1
        return rk
    ind=[S for k in range(d+1) for S in itertools.combinations(range(d),k) if k==0 or rank([vecs[i] for i in S])==k]
    return [set(S) for S in ind], max(len(S) for S in ind)
if __name__=="__main__":
    random.seed(int(sys.argv[1])); T=time.time(); seen=set(); nt=0; mn=9
    while time.time()-T<float(sys.argv[2]):
        q=random.choice([2,3,5]); r=random.choice([2,3,4]); d=random.randint(r+1,6)
        v=[tuple(random.randrange(q) for _ in range(r)) for _ in range(d)]
        if any(not any(x) for x in v): continue
        ind,rk=linear(v,q); key=(d,min(tuple(sorted(sum(1<<p[i] for i in S) for S in ind)) for p in [list(range(d))]))
        if key in seen: continue
        seen.add(key)
        for n in range(2,{3:16,4:12,5:9,6:7}[d]+1):
            if (n*rk//d+1)**d>60000 or n*rk//d<2: continue
            c=P(ind,d,n,rk); nt+=1
            while c and c[-1]==0:c.pop()
            for k in range(1,len(c)-1): mn=min(mn,c[k]**2/(c[k-1]*c[k+1]))
            if not realrooted(c): print("FAIL",q,v,n,c,flush=True)
    print("matroids",len(seen),"polys",nt,"min newton",mn)

# independent verifier: Python integers only. Rows rebuilt from a different formula: prod_{j>=k}(1-z^j)^{-M_j(q)} = (1-qz)^{-1} prod_{j<k}(1-z^j)^{M_j(q)}
import json,sys,time
from math import comb
from multiprocessing import Pool
S={int(n):v for n,v in json.load(open("separators.json")).items()}; N=max(S)+1
def mob(n):
    r=1;p=2
    while n>1:
        if n%p==0:
            n//=p
            if n%p==0:return 0
            r=-r
        p+=1
    return r
def necklace(j,q):
    s=sum(mob(d)*q**(j//d) for d in range(1,j+1) if j%d==0); assert s%j==0; return s//j
def fvals(k,q):
    a=[1]+[0]*N
    for j in range(1,k):
        m=necklace(j,q); b=[0]*(N+1); i=0;c=1
        while i*j<=N and c: b[i*j]=(-1)**i*c; c=c*(m-i)//(i+1); i+=1
        a=[sum(a[u]*b[v-u] for u in range(v%j if False else 0,v+1) if b[v-u]) for v in range(N+1)]
    for v in range(1,N+1): a[v]+=q*a[v-1]
    return a
def row(F,n): return [sum((-1)**j*comb(n+1,j)*F[r-j+1][n] for j in range(r+1)) for r in range(n)]
def sg(c,num,e):
    v=0;sh=0
    for x in reversed(c): v=v*num+(x<<sh); sh+=e
    return (v>0)-(v<0)
def job(k):
    F={0:[1]+[0]*N}; 
    for q in range(1,N+2): F[q]=fvals(k,q)
    tests=0
    for n in range(max(6,k),N+1):
        if k>n//2+1 and k!=n: continue   # rows with k>n/2 contain only n-cycles, all equal to k=n
        c=row(F,n); assert c[0]==0 and c[-1]==0 and c[1]>0 and c[-2]>0; c=c[1:-1]
        if n in S:            # as D_{n,k}: d=n-3 zeros, one in each (y_{2i-1},y_{2i})
            y=S[n];d=n-3; assert len(y)==2*d
            for i,(a,e) in enumerate(y,1): assert sg(c,a,e)==(-1)**(d-i//2),(k,n,i); tests+=1
        if n-1 in S:          # as D_{n,k'}: d+1=n-3 zeros, one in each of (-inf,y1),(y2,y3),...,(y_{2d},0)
            y=S[n-1];d=n-4
            for i,(a,e) in enumerate(y,1): assert sg(c,a,e)==(-1)**(d+1-(i+1)//2),(k,n,i,'b'); tests+=1
    return tests
if __name__=="__main__":
    from fractions import Fraction as Q
    for n,y in S.items():
        v=[Q(a,2**e) for a,e in y]; assert all(p<q for p,q in zip(v,v[1:])) and v[-1]<0
    # k and n representatives: k<=n//2+1 (k>n/2 all equal)
    t=time.time()
    with Pool(2) as P: tot=sum(P.imap_unordered(job,range(3,N+1),chunksize=1))
    print("all exact sign tests pass:",tot,"sizes n =",min(S),"..",max(S),f"{time.time()-t:.0f}s")

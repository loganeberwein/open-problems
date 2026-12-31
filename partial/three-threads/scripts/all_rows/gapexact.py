"""exact: for f,g with coefficients >=0,  |t f'/f - t g'/g| <= 1 for all t>0  <=>  D+ = fg + t(f'g-fg') >=0 and D- = fg - t(f'g-fg') >= 0 on t>0.
 compare with compatibility, pair by pair, for all pairs X_i,X_j occurring in some order"""
from rules import *
from flint import fmpz_poly,fmpq_poly
from corner_all import *
T_=fmpz_poly([0,1])
def pos(p):
    c=[int(x) for x in p.coeffs()]
    if all(x>=0 for x in c):return True
    while c and c[0]==0:c.pop(0)
    if c[0]<0 or c[-1]<0:return False
    p=fmpz_poly(c)
    for q,e in p.factor()[1]:           # sign change at a positive zero of odd multiplicity
        if e%2 and q.degree()>0:
            # Sturm count of positive zeros
            a=fmpq_poly(q);b=fmpq_poly(q.derivative());s=[a,b]
            while s[-1].degree()>0:s.append(-(s[-2]%s[-1]))
            v0=[x[0] for x in s];vi=[x[x.degree()] if x.degree()>=0 else 0 for x in s]
            ch=lambda v:(lambda w:sum((w[i]>0)!=(w[i+1]>0) for i in range(len(w)-1)))([x for x in v if x!=0])
            if ch(v0)-ch(vi)>0:return False
    return True
def gap(f,g):
    w=T_*(f.derivative()*g-f*g.derivative());return pos(f*g+w) and pos(f*g-w)
def job(l):
    cs=corners(l);r=len(cs);X={}
    for c in range(r):
        o=[x for x in range(r) if x!=c]
        for j in range(r):
            for S in itertools.combinations(o,j):q=GG(l,(cs[c],),tuple(cs[x] for x in S));X[c,S]=(fmpz_poly([int(x) for x in q.coeffs()]),rr(q))
    prs=set()
    for p in itertools.permutations(range(r)):
        L=[(c,tuple(sorted(p[:i]))) for i,c in enumerate(p)];prs|=set(itertools.combinations(L,2))
    R=collections.Counter();ex=[]
    for u,v in prs:
        a=gap(X[u][0],X[v][0]);b=bool(comp(X[u][1],X[v][1]));R[a,b]+=1
        if a!=b:ex.append((l,u,v,a,b))
    return R,ex
if __name__=="__main__":
    for q,N in ((3,int(sys.argv[1])),(4,int(sys.argv[2])),(5,int(sys.argv[3]))):
        J=[l for n in range(6,N+1) for k in range(q,n) for l in parts(n,k) if len(corners(l))==q];R=collections.Counter();E=[]
        with Pool(2) as p:
            for a,b in p.imap_unordered(job,J,4):R+=a;E+=b
        print(q,'corners, size<=',N,len(J),'shapes; (gap<=1 on t>0, compatible):',dict(R),'mismatch',len(E),sorted(E,key=lambda x:sum(x[0]))[:4],flush=True)

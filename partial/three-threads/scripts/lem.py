# exact tests of the lemmas: shift, contraction<deletion, truncation<matroid, for boards with mixed rows
import random,itertools,sys,time
from flint import fmpz_poly
from mat import linear
def mul(P,row):  # P: dict vec->int ; row: list of (frozenset cols, weight)
    Q={}
    for v,c in P.items():
        for S,w in row:
            u=list(v)
            for i in S:u[i]+=1
            u=tuple(u);Q[u]=Q.get(u,0)+c*w
    return Q
def F(P,a):
    d=len(a);m=max((max(v) for v in P),default=0)+max(a)+1; out=[]
    for k in range(m+1):
        out.append(P.get(tuple(k-x for x in a),0))
    while out and out[-1]==0: out.pop()
    return out
def signed(p,x,den): # sign of p(x/den)
    s=0;n=len(p)-1
    for i,c in enumerate(p): s+=c*x**i*den**(n-i)
    return (s>0)-(s<0)
def roots(p):
    r=[];q=fmpz_poly(p)
    for f,m in q.factor()[1]:
        for z,_ in f.complex_roots():
            if not z.imag.contains(0): return None
            r+= [(z.real,str(f))]*m
    return r
def prec(f,g):
    """f<<g weakly: N_f<=N_g<=N_f+1 at all generic x<0; None if zero"""
    if not f or not g: return None
    a,b=roots(f),roots(g)
    if a is None or b is None: return False
    pts=[(x,s,0) for x,s in a]+[(x,s,1) for x,s in b]
    # group identical algebraic numbers (same irreducible factor and overlapping balls)
    pts.sort(key=lambda t:-float(t[0].mid())); nf=ng=0;i=0
    while i<len(pts):
        j=i
        while j<len(pts) and pts[j][1]==pts[i][1] and pts[j][0].overlaps(pts[i][0]):
            if pts[j][2]: ng+=1
            else: nf+=1
            j+=1
        if j<len(pts) and pts[j][0].overlaps(pts[i][0]): 
            # different factors, unresolved ordering
            return 'undecided'
        if not(nf<=ng<=nf+1): return False
        i=j
    return True
def urow(K,c,u): return [(frozenset(S),__import__('math').prod(c[i] for i in S)*u[len(S)]) for s in range(len(K)+1) if s<len(u) and u[s] for S in itertools.combinations(K,s)]
def prow(cl,c,u):
    K=[i for C in cl for i in C]; w={i:t for t,C in enumerate(cl) for i in C}
    return [(frozenset(),u[0])]+[(frozenset([i]),u[1]*c[i]) for i in K]+[(frozenset([i,j]),u[2]*c[i]*c[j]) for i,j in itertools.combinations(K,2) if w[i]!=w[j]]
def lc(n):
    while True:
        u=[random.randint(1,9) for _ in range(n)]
        if all(u[i]**2>=u[i-1]*u[i+1] for i in range(1,n-1)): return u
def rpart(K):
    K=K[:];random.shuffle(K);cl=[]
    for i in K:
        if cl and random.random()<.55: random.choice(cl).append(i)
        else: cl.append([i])
    return cl
def rrow(d):
    K=[i for i in range(d) if random.random()<.85] or [0]; c=[random.randint(1,4) for _ in range(d)]
    if random.random()<.5: return urow(K,c,lc(random.randint(1,len(K)+1)))
    return prow(rpart(K),c,lc(3))
if __name__=="__main__":
    random.seed(int(sys.argv[1]));T=time.time();cnt={}
    def rec(name,r,info):
        k=(name,str(r));cnt[k]=cnt.get(k,0)+1
        if r is False and cnt[k]<=2: print("VIOLATION",name,info,flush=True)
    while time.time()-T<float(sys.argv[2]):
        d=random.randint(2,5); n=random.randint(1,6 if d<5 else 5); P={(0,)*d:1}; 
        for _ in range(n): P=mul(P,rrow(d))
        a=[random.choice([0,0,0,1,2]) for _ in range(d)]; f=F(P,a)
        if f: rec('real',roots(f) is not None,(a,f))
        i=random.randrange(d);b=a[:];b[i]+=1; rec('shift',prec(f,F(P,b)),(a,i))
        # contraction < deletion for a rank-2 row
        K=list(range(d));cl=rpart(K);c=[random.randint(1,4) for _ in range(d)];u=lc(3); C=cl[0]; D=[x for x in K if x not in C]; Cm=C[1:]
        v=urow(D,c,[u[1],u[2]]); w=prow(([Cm] if Cm else [])+cl[1:],c,u) if (Cm or cl[1:]) else [(frozenset(),u[0])]
        rec('P-lemma',prec(F(mul(P,v),a),F(mul(P,w),a)),(a,cl,c,u))
    print(cnt)

# ROOTED FORM. p=m-1. H on p*r+1 vertices with a proper p-colouring, classes X0 (size r+1), X1..X_{p-1} (size r).
# Z = set of vertices with no neighbour in the root. D_H(v) <= bound(v)-1 (v not in Z), <= bound(v) (v in Z).
# bound: normal m-1; i-th high (i=2..m) max(m,2m-1-i).  Z meets X1 (wlog).  Claim: some v in Z has H-v equitably p-colourable.
import sys,itertools,random,time
from pysat.solvers import Cadical153
def pats(p,h):
    # placement of highs in classes; class 0 and class 1 are distinguished, 2.. interchangeable
    out=[]
    for t in itertools.product(range(p),repeat=h):
        nxt=2;ok=True
        for c in t:
            if c>nxt: ok=False;break
            if c==nxt: nxt+=1
        if ok: out.append(t)
    return out
def setup(r,m,pat,bump=None):
    p=m-1;classes=[];pos=0
    for s in [r+1]+[r]*(p-1): classes.append(list(range(pos,pos+s)));pos+=s
    n=pos;bd=[m-1]*n;used=[0]*p
    for j,c in enumerate(pat):
        i=j+2
        if used[c]>=len(classes[c]): return None
        bd[classes[c][used[c]]]=max(m,2*m-1-i)+(1 if bump==i else 0);used[c]+=1
    col=[0]*n
    for i,C in enumerate(classes):
        for v in C: col[v]=i
    return n,classes,bd,col
def equi(X,adj,r,budget=[0]):
    if not X: return []
    v=max(X,key=lambda a:(len(adj[a]&X),random.random()))
    L=sorted(X-{v}-adj[v],key=lambda a:(-len(adj[a]&X),random.random()))
    def ext(C,L):
        if len(C)==r:
            R=equi(X-set(C),adj,r);return None if R is None else R+[tuple(C)]
        for i,x in enumerate(L):
            if len(L)-i<r-len(C): return None
            R=ext(C+[x],[y for y in L[i+1:] if y not in adj[x]])
            if R is not None: return R
        return None
    return ext([v],L)
def build(r,m,pat,bump=None):
    st=setup(r,m,pat,bump)
    if st is None: return None
    n,classes,bd,col=st;var={};inv=[None]
    for a,b in itertools.combinations(range(n),2):
        if col[a]!=col[b]: var[a,b]=var[b,a]=len(inv);inv.append(('e',a,b))
    z=[]
    for v in range(n): z.append(len(inv));inv.append(('z',v))
    cl=[];tag=[]
    for v in range(n):
        N=[x for x in range(n) if col[x]!=col[v]]
        for T in itertools.combinations(N,bd[v]): cl.append([z[v]]+[-var[v,x] for x in T]);tag.append(('d',v,T))
        for T in itertools.combinations(N,bd[v]+1): cl.append([-var[v,x] for x in T]);tag.append(('D',v,T))
    cl.append([z[v] for v in classes[1]]);tag.append(('Z',))
    return n,classes,bd,col,var,inv,z,cl,tag
def cegar(r,m,pat,bump=None,limit=1e9,nsym=12):
    random.seed(1);b=build(r,m,pat,bump)
    if b is None: return None
    n,classes,bd,col,var,inv,z,cl,tag=b;p=m-1;t0=time.time()
    s=Cadical153(bootstrap_with=cl)
    norm=[[v for v in C if bd[v]==m-1] for C in classes];nv=len(inv)-1
    allhi=[v for v in range(n) if bd[v]>m-1]
    def sym():
        q=list(range(n))
        for N in norm:
            t=N[:];random.shuffle(t)
            for x,y in zip(N,t): q[x]=y
        if p>3: pass
        return q
    seen=set();it=0
    while s.solve():
        if time.time()-t0>limit: return ('TIMEOUT',it,len(seen))
        M=set(x for x in s.get_model() if x>0);adj=[set() for _ in range(n)]
        for x in M:
            if inv[x][0]=='e': _,a,b_=inv[x];adj[a].add(b_);adj[b_].add(a)
        Zs=[v for v in range(n) if z[v] in M];random.shuffle(Zs);found=[]
        for v in Zs:
            R=equi(frozenset(range(n))-{v},adj,r)
            if R is not None: found.append((v,R))
            if len(found)>=2: break
        if not found: return ('COUNTEREXAMPLE',bd,classes,Zs,[(a,b_) for a in range(n) for b_ in adj[a] if a<b_])
        for v,R in found:
            for j in range(nsym):
                q=sym() if j else list(range(n))
                P=(q[v],tuple(sorted(tuple(sorted(q[x] for x in C)) for C in R)))
                if P in seen: continue
                seen.add(P);c=[-z[q[v]]]+[var[x,y] for C in P[1] for x,y in itertools.combinations(C,2) if (x,y) in var]
                s.add_clause(c);cl.append(c);tag.append(('p',P))
        it+=1
    return ('UNSAT',it,len(seen),round(time.time()-t0,1),cl,tag,inv,b)
def job(a):
    r,m,pat,lim,bump=a;R=cegar(r,m,pat,bump,lim)
    return a,(R if R is None or R[0]!='UNSAT' else R[:4])
if __name__=="__main__":
    from multiprocessing import Pool
    r,m,lim=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);bump=int(sys.argv[4]) if len(sys.argv)>4 else None
    P=pats(m-1,m-1)
    with Pool(2) as pool:
        c={}
        for a,R in pool.imap_unordered(job,[(r,m,q,lim,bump) for q in P]):
            k=R[0] if R else 'IMPOSSIBLE';c[k]=c.get(k,0)+1
            if k!='UNSAT' or lim>1e8: print(a[2],R,flush=True)
        print(r,m,bump,c,flush=True)

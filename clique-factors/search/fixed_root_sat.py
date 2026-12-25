# Fixed-root search, one placement pattern of the high vertices per process.
import sys,itertools,time,random
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def run(k,m,pat,tl,verbose=True):
    # pat[i] = class index (0 = big class, 1.. = others) of high vertex i+1
    random.seed(1);n=k*m;P=IDPool();E={}
    for a,b in itertools.combinations(range(n),2): E[a,b]=E[b,a]=P.id((a,b))
    S=list(range(k-1));classes=[S];pos=k-1
    for s in [k+1]+[k]*(m-2): classes.append(list(range(pos,pos+s)));pos+=s
    bd=[m-1]*n;bd[0]=max(m,2*m-2);used=[0]*m;used[0]=1
    for i,c in enumerate(pat):
        if used[c+1]>=len(classes[c+1]): return None
        bd[classes[c+1][used[c+1]]]=max(m,2*m-3-i);used[c+1]+=1
    cl=[]
    for C in classes:
        for a,b in itertools.combinations(C,2): cl.append([-E[a,b]])
    for v in range(n): cl+=CardEnc.atmost([E[v,x] for x in range(n) if x!=v],bd[v],vpool=P,encoding=EncType.seqcounter).clauses
    if -1 in pat:  # some vertex outside S has no neighbour in S
        aux=[]
        for v in range(k-1,n):
            t=P.id(('n',v));aux.append(t)
            for x in S: cl.append([-t,-E[v,x]])
        cl.append(aux)
    # movable (normal) vertices inside each class
    norm=[[v for v in C if bd[v]==m-1] for C in classes]
    s=Cadical153(bootstrap_with=cl);t0=time.time();it=0;SS=set(S)
    def sym():
        p=list(range(n))
        for N in norm:
            q=N[:];random.shuffle(q)
            for a,b in zip(N,q): p[a]=b
        return p
    def eq(X,adj):
        if not X: return []
        v=max(X,key=lambda a:(len(adj[a]&X),random.random()))
        L=sorted(X-{v}-adj[v],key=lambda a:(-len(adj[a]&X),random.random()))
        def ext(C,L):
            if len(C)==k:
                r=eq(X-set(C),adj); return None if r is None else r+[tuple(C)]
            for i,x in enumerate(L):
                if len(L)-i<k-len(C): return None
                r=ext(C+[x],[y for y in L[i+1:] if y not in adj[x]])
                if r is not None: return r
            return None
        return ext([v],L)
    while True:
        if not s.solve(): return ("UNSAT",it,round(time.time()-t0))
        M=set(x for x in s.get_model() if x>0);adj=[set() for _ in range(n)]
        for a,b in itertools.combinations(range(n),2):
            if E[a,b] in M: adj[a].add(b);adj[b].add(a)
        found=[]
        for v in range(k-1,n):
            if adj[v]&SS: continue
            r=eq(frozenset(range(n))-SS-{v},adj)
            if r is not None: found.append(r+[tuple(S)+(v,)])
            if len(found)>=2: break
        if not found and -1 in pat:
            r=eq(frozenset(range(n)),adj)
            if r is not None: found.append(r)
        if not found: return ("COUNTEREXAMPLE",adj)
        for r in found:
            for j in range(12):
                p=sym() if j else list(range(n))
                s.add_clause([E[p[a],p[b]] for C in r for a,b in itertools.combinations(C,2)])
        it+=1
        if time.time()-t0>tl: return ("TIMEOUT",it)
def pats(m,T):
    seen=set()
    for p in itertools.product(range(-1,m-1),repeat=T-1):
        # relabel the equal classes 1..m-2 in order of appearance
        mp={0:0,-1:-1};q=[]
        for c in p:
            if c not in mp: mp[c]=len(mp)-1
            q.append(mp[c])
        seen.add(tuple(q))
    return sorted(seen)
if __name__=="__main__":
    from multiprocessing import Pool
    k,m,T,tl=map(int,sys.argv[1:5])
    PP=[p for p in pats(m,T) if (-1 in p)==(sys.argv[5]=='S')]
    with Pool(2) as pool:
        for p,r in zip(PP,pool.starmap(run,[(k,m,p,tl) for p in PP],chunksize=1)): print(k,m,T,p,r,flush=True)

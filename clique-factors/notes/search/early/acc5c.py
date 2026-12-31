# Rooted_3(r,m): p=m-1 classes X0 (r+1), W1..Wa accessible, X2.. not. two highs. a>=2.
# exhaustive: state constraints + lazily "v in Z => H-v not equitably p-colourable"
import sys,itertools,random,time
from pysat.solvers import Cadical153
from rooted import equi
def run(r,m,a,hp,limit=300,extra=None,seed=1,bump=(0,0),retmodel=False):
    random.seed(seed);p=m-1;q0=m-2
    C=[list(range(r+1))]+[list(range(r+1+i*r,r+1+(i+1)*r)) for i in range(p-1)];n=p*r+1
    col={v:i for i,c in enumerate(C) for v in c};used=[0]*p;H=[]
    for c in hp:
        if used[c]>=len(C[c]): return ('IMPOSSIBLE',)
        H.append(C[c][used[c]]);used[c]+=1
    bd=[q0]*n;bd[H[0]]=2*q0+bump[0];bd[H[1]]=2*q0-1+bump[1]   # bounds for v not in Z; +1 in Z
    nv=0;var={};z={};inv={}
    for x,y in itertools.combinations(range(n),2):
        if col[x]!=col[y]: nv+=1;var[x,y]=var[y,x]=nv;inv[nv]=(x,y)
    for v in range(n): nv+=1;z[v]=nv
    cl=[]
    A=list(range(1,a+1));Bc=[0]+list(range(a+1,p));B=[v for c in Bc for v in C[c]]
    for v in range(n):
        N=[x for x in range(n) if col[x]!=col[v]]
        if len(N)>=bd[v]+1:
            for T in itertools.combinations(N,bd[v]+1): cl.append([z[v]]+[-var[v,x] for x in T])
        if len(N)>=bd[v]+2:
            for T in itertools.combinations(N,bd[v]+2): cl.append([-var[v,x] for x in T])
    for y in B:
        cl.append([-z[y]])
        for c in A: cl.append([var[y,x] for x in C[c]])
    # accessibility: W1 meets Z; Wi meets Z or has an arc to an earlier one
    arc={}
    for c in A:
        lits=[z[v] for v in C[c]]
        for d in range(1,c):
            for v in C[c]:
                nv+=1;lits.append(nv)
                for x in C[d]: cl.append([-nv,-var[v,x]])
        cl.append(lits)
    s=Cadical153(bootstrap_with=cl);ALL=cl;t0=time.time();it=0;seen=set()
    norm=[[v for v in c if v not in H] for c in C]
    while s.solve():
        if time.time()-t0>limit: return ('TIMEOUT',it,len(seen))
        M=set(x for x in s.get_model() if x>0);adj=[set() for _ in range(n)]
        for i in inv:
            if i in M: x,y=inv[i];adj[x].add(y);adj[y].add(x)
        Zs=[v for v in range(n) if z[v] in M];f=0
        for v in Zs:
            for rep in range(2):
                R=equi(frozenset(range(n))-{v},adj,r)
                if R is None: break
                f=1
                for j in range(16):
                    pm=list(range(n))
                    if j:
                        for N in norm:
                            t=N[:];random.shuffle(t)
                            for x,y in zip(N,t): pm[x]=y
                    P=(pm[v],tuple(sorted(tuple(sorted(pm[x] for x in K)) for K in R)))
                    if P in seen: continue
                    seen.add(P);pc=[-z[P[0]]]+[var[x,y] for K in P[1] for x,y in itertools.combinations(K,2) if (x,y) in var];s.add_clause(pc);ALL.append(pc)
        if not f: return ('COUNTEREXAMPLE',H,Zs,[inv[i] for i in inv if i in M])
        it+=1
    if retmodel: return ALL,nv
    return ('UNSAT',it,len(seen),round(time.time()-t0,1))
def job(a): return a,run(*a)
if __name__=="__main__":
    from multiprocessing import Pool
    r,m=int(sys.argv[1]),int(sys.argv[2]);lim=float(sys.argv[3]);J=[]
    for a in range(m-2,1,-1):
        for hp in itertools.product(range(m-1),repeat=2):
            # inaccessible classes 'a+1..' interchangeable
            f=[c for c in hp if c>a];
            if f and f[0]!=a+1: continue
            if len(f)==2 and f[1]>a+2: continue
            J.append((r,m,a,hp,lim))
    with Pool(2) as P:
        for a,R in P.imap_unordered(job,J): print(a[:4],R,flush=True)

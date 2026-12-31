"""One top-level subcase (neighbourhood in B of the first distinguished vertex fixed) solved with one incremental solver:
the second-level subcases are assumptions; an UNSAT core contained in later subcases disposes of them."""
from cube import *
def work2(j):
    r,m,a,hp,bd,lab,L,images,pool=j;c=Case(r,m,a,hp,bd);c.bd=bd;t0=time.time();n=c.n
    rng=random.Random(hash(lab)%10**6);s=Cadical153(bootstrap_with=c.cl)
    for q in pool: s.add_clause(q)
    for l in L: s.add_clause([l])
    subs=split(c,lab,L,1) if len(c.D)>1 else [(lab,L)];rng.shuffle(subs)
    base=set(L);todo=[(lb,[l for l in S if l not in base]) for lb,S in subs];cores=[];solved=skipped=it=0
    out=(U*8)();arr=(U*n)();seen=set();lazy=[];full=(1<<n)-1;var,z,inv=c.var,c.z,c.inv
    for lb,As in todo:
        S=set(As)
        if any(k<=S for k in cores): skipped+=1;continue
        while s.solve(assumptions=As):
            M=s.get_model();adj=[0]*n;it+=1
            for v,(x,y) in inv.items():
                if M[v-1]>0: adj[x]|=1<<y;adj[y]|=1<<x
            for i in range(n): arr[i]=adj[i]
            Zs=[v for v in range(n) if M[z[v]-1]>0];f=0
            for v in Zs:
                for rep in range(3):
                    if not lib.equi(arr,n,r,full&~(1<<v),rng.getrandbits(31),out): break
                    f=1;K=[[x for x in range(n) if out[i]>>x&1] for i in range(c.p)]
                    for jj in range(images):
                        pm=list(range(n))
                        if jj:
                            for N in c.norm:
                                t=N[:];rng.shuffle(t)
                                for x,y in zip(N,t): pm[x]=y
                            if len(c.free)>1:
                                q=c.free[:];rng.shuffle(q);p2=list(range(n))
                                for cc,d in zip(c.free,q):
                                    for x,y in zip(c.C[cc],c.C[d]): p2[x]=y
                                pm=[p2[x] for x in pm]
                        P=(pm[v],tuple(sorted(tuple(sorted(pm[x] for x in k)) for k in K)))
                        if P in seen: continue
                        seen.add(P);q=[-z[P[0]]]+[var[e] for k in P[1] for e in itertools.combinations(k,2) if e in var];s.add_clause(q)
                        if jj<3: lazy.append(q)
            if not f: return ('COUNTEREXAMPLE',0,Zs,[inv[v] for v in inv if M[v-1]>0]),lab,[],0
        solved+=1;k=frozenset(s.get_core() or []);cores.append(k)
        if not k: break
    return ('UNSAT',solved,skipped,it,len(todo)),lab,lazy,round(time.time()-t0,1)
def solve2(P,r,m,a,hp,bd,images=60,verbose=False,keep=4000):
    c=Case(r,m,a,hp,bd)
    if not c.ok: return 'IMPOSSIBLE',0,0,0
    c.bd=bd;Q=split(c,(),[],0);random.Random(3).shuffle(Q);pool=[];tot=[0,0,0,0];run=[];T=time.time()
    import collections
    Q=collections.deque(Q)
    while Q or run:
        while Q and len(run)<2:
            lab,L=Q.popleft();run.append(P.apply_async(work2,((r,m,a,hp,bd,lab,L,images,random.sample(pool,min(len(pool),keep))),)))
        for x in run:
            if x.ready():
                run.remove(x);R,lab,lz,t=x.get()
                if R[0]!='UNSAT':
                    for y in run: y.wait()
                    return R[0],R,0,0
                pool+=lz;tot[0]+=1;tot[1]+=R[1];tot[2]+=R[4];tot[3]+=t
                if verbose: print('  ',[sum(q) for q in lab[0]],R,t,f"{time.time()-T:.0f}",flush=True)
                break
        else: time.sleep(.02)
    return 'UNSAT',tot[0],tot[1],round(tot[3])
if __name__=="__main__":
    with Pool(2) as P: print(solve2(P,3,6,1,(1,1),(8,7),verbose=True))

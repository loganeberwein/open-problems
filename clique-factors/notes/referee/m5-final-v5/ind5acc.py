"""As ind.py, r=4 (any r): the clauses 'H-z has no equitable 4-colouring' are added on demand (all those with <=3 moved vertices at once).  Still from the definition only.
MODE plain: nothing else.  MODE acc: n01 and all three classes accessible, in the order 1,2,3 (then the three classes are not interchangeable: give the placements explicitly).
MODE n01: additionally |Z| least (N0) and most edges (N1)."""
import itertools as it,sys,time,ctypes,random
from multiprocessing import Pool
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
L_=ctypes.CDLL('./fc.so')
def job(a):
    r,pl,extra,mode,TL=a;t0=time.time();n=4*r+1;C=[list(range(r+1))]+[list(range(r+1+i*r,r+1+i*r+r)) for i in range(3)];own=[0]*n
    for i,c in enumerate(C):
        for v in c: own[v]=i
    if any(pl.count(i)>len(C[i]) for i in range(4)): return pl,'nofit',0,0
    cnt=[0]*4;hv=[]
    for c in pl: hv.append(C[c][cnt[c]]);cnt[c]+=1
    E={};nv=0
    for u,v in it.combinations(range(n),2):
        if own[u]!=own[v]: nv+=1;E[u,v]=nv
    Z={v:nv+i+1 for i,v in enumerate(range(r+1,n))};nv+=len(Z);cap={v:3 for v in range(n)};cap.update(zip(hv,(6+extra,5+extra,4+extra,4+extra)));cl=[[Z[v] for v in C[1]]];e=lambda u,v:E.get((min(u,v),max(u,v)))
    full={}
    for v in range(n):
        L=[e(u,v) for u in range(n) if e(u,v)]+([-Z[v]] if v in Z else []);k=cap[v]+(v in Z)
        if k<len(L): q=CardEnc.atmost(L,k,nv,encoding=EncType.seqcounter);nv=max(nv,q.nv);cl+=q.clauses
        if mode in ('n01','acc'): nv+=1;f=full[v]=nv;q=CardEnc.atleast(L,k,nv,encoding=EncType.seqcounter);nv=max(nv,q.nv);cl+=[c+[-f] for c in q.clauses]
    if mode in ('n01','acc'):
        cl+=[[x,full[u],full[v]] for (u,v),x in E.items()]
        for u,v in it.permutations(Z,2): cl.append([-Z[u],-Z[v],full[u]])
    for c in C:
        nm=[v for v in c if v not in hv]
        for a_,b in zip(nm,nm[1:]):
            eq=None
            for p,q in ([(Z[a_],Z[b])] if a_ in Z else [])+[(e(a_,h),e(b,h)) for h in hv if e(a_,h)]:
                P=[] if eq is None else [-eq];cl.append(P+[p,-q]);nv+=1;cl+= [P+[nv,p,q],P+[nv,-p,-q]];eq=nv
    if mode=='acc':                                 # a=3: class i meets Z or has a vertex without neighbour in an earlier class (order 1,2,3); all classes accessible, so x's class matters
        miss={}
        for i in (1,2,3):
            for v in C[i]:
                for j in range(1,i):
                    nv+=1;miss[v,j]=nv;cl+=[[-nv,-e(v,u)] for u in C[j]]
        for i in (2,3): cl.append([Z[v] for v in C[i]]+[miss[v,j] for v in C[i] for j in range(1,i)])
    S=Cadical153(bootstrap_with=cl);seen=set();sizes=[r+1,r,r,r]
    def add(z,co):
        g=[[v for v in range(n) if v!=z and co[v]==c] for c in range(4)];key=(z,frozenset(map(tuple,g)))
        if key in seen: return 0
        seen.add(key);assert all(len(q)==r for q in g);S.add_clause([-Z[z]]+[E[p] for q in g for p in it.combinations(q,2) if p in E]);return 1
    for z in Z:
        for k in (1,2,3):
            for M in it.combinations([v for v in range(n) if v!=z],k):
                for T in it.product(range(4),repeat=k):
                    if any(own[v]==c for v,c in zip(M,T)): continue
                    s=sizes[:];s[own[z]]-=1
                    for v,c in zip(M,T): s[own[v]]-=1;s[c]+=1
                    if s==[r]*4: co=own[:];[co.__setitem__(v,c) for v,c in zip(M,T)];add(z,co)
    A=(ctypes.c_uint32*32)();O=(ctypes.c_int*32)(*own);buf=(ctypes.c_int*(32*n*64))();nor=[[v for v in c if v not in hv] for c in C];it_=0
    while True:
        if time.time()-t0>TL: return pl,'timeout',len(seen),round(time.time()-t0,1)
        if not S.solve(): return pl,'UNSAT',len(seen),round(time.time()-t0,1)
        it_+=1;M=S.get_model();
        for v in range(n): A[v]=0
        for (u,v),x in E.items():
            if M[x-1]>0: A[u]|=1<<v;A[v]|=1<<u
        zz=sum(1<<v for v,x in Z.items() if M[x-1]>0);k=L_.find(n,r,A,O,zz,12,buf)
        if k==0: return pl,'SAT',len(seen),round(time.time()-t0,1)
        new=0
        for j in range(k):
            co=list(buf[j*32:j*32+n]);z=buf[j*32+31]
            if not add(z,co): continue
            new+=1
            for _ in range(6):                      # images under permutations of the normal vertices of each class
                f=list(range(n))
                for c in nor: d=c[:];random.shuffle(d);[f.__setitem__(x,y) for x,y in zip(c,d)]
                c2=[0]*n
                for v in range(n): c2[f[v]]=co[v]
                add(f[z],c2)
if __name__=='__main__':
    from collections import Counter
    r=int(sys.argv[1]);ex=int(sys.argv[2]);mode=sys.argv[3];TL=float(sys.argv[4]);w=int(sys.argv[5])
    P=[p for p in it.product(range(4),repeat=4) if p[2]<=p[3]];can=lambda p:min(tuple(q[:2])+tuple(sorted(q[2:])) for q in (p,tuple({2:3,3:2}.get(x,x) for x in p)));P=sorted({can(p) for p in P},key=lambda p:(-p.count(0),p))
    if len(sys.argv)>6: import ast;P=ast.literal_eval(sys.argv[6])
    c=Counter();T=time.time()
    with Pool(w) as W:
        for x in W.imap_unordered(job,[(r,p,ex,mode,TL) for p in P]): c[x[1]]+=1;print(x,round(time.time()-T),flush=True)
    print('r',r,'extra',ex,mode,dict(c),round(time.time()-T))

"""Exhaustive check of Rooted(r,m) with high vertices, by placement, for a counterexample chosen as follows:
 (N0) |Z| least, then (N1) number of edges largest, then (N2) a best state.
Consequences used as clauses:
 N0: |Z|=1, or every v in Z has degree bd(v)+1 (otherwise v can be taken out of Z).
 N1: two non-adjacent vertices in different classes: one of them has full degree (bd, or bd+1 in Z).
 N2: no state of H is better.  Order of states: number a of accessible size-r classes; then the weight W of the high vertices in accessible classes.
     A lazily added clause of type S shows a partition with a certified set A0 of accessible classes with |A0|>a, or |A0|=a and larger weight.
     (If the true accessible set is larger than A0 the state is better anyway.)
 F: lazily, z_v => an edge inside a class of an equitable partition of H-v.
 N3: normal vertices of a class are interchangeable: sorted by (in Z, adjacency to the high vertices)."""
import sys,itertools,random,time,ctypes,os
from pysat.solvers import Cadical153
HERE=os.path.dirname(os.path.abspath(__file__));lib=ctypes.CDLL(os.path.join(HERE,'equi.so'));U=ctypes.c_uint32
def atleast(lits,k,new,cl,cond):
    n=len(lits)
    if k<=0: return
    if k>n: cl.append([-cond]);return
    s={}
    def S(i,j):
        if j==0: return None
        if j>i: return False
        if (i,j) not in s:
            v=new();s[i,j]=v;a=S(i-1,j);b=S(i-1,j-1);L=[-v]
            if a not in (None,False): L.append(a)
            cl.append(L+[lits[i-1]])
            if b is False: cl.append(L)
            elif b is not None: cl.append(L+[b])
        return s[i,j]
    cl.append([-cond,S(n,k)])
class Best:
    N1=True
    CARD=False
    ANYACC=False      # accessibility relaxed: every accessible class has a vertex in Z or a vertex missing another accessible class, and Z is not empty
    def __init__(self,r,m,a,hp,bd,wt=None,order=True):
        self.r,self.m,self.a,self.hp,self.bd=r,m,a,hp,bd;p=m-1;self.p=p;self.wt=wt or [b if b else 1 for b in bd]
        C=[list(range(r+1))]+[list(range(r+1+i*r,r+1+(i+1)*r)) for i in range(p-1)];n=p*r+1;self.n=n;self.C=C
        col={v:i for i,c in enumerate(C) for v in c};used=[0]*p;H=[];self.ok=True
        for c in hp:
            if used[c]>=len(C[c]): self.ok=False;return
            H.append(C[c][used[c]]);used[c]+=1
        self.H=H;D=[m-2]*n
        for x,b in zip(H,bd): D[x]=b
        self.deg=D;self.nv=0;self.var=var={};self.inv=inv={};cl=[];new=self.new;self.col=col
        for x,y in itertools.combinations(range(n),2):
            if col[x]!=col[y]: v=new();var[x,y]=var[y,x]=v;inv[v]=(x,y)
        self.z=z=[new() for _ in range(n)];A=set(range(1,a+1));self.A=A;self.B={v for v in range(n) if col[v] not in A}
        nb={v:[x for x in range(n) if col[x]!=col[v]] for v in range(n)}
        for v in range(n):
            if D[v] is None: continue
            if v in self.B: ks=((D[v]+1,[]),)
            else: ks=((D[v]+1,[z[v]]),(D[v]+2,[]))
            if self.CARD: 
                k0=ks[0][0]+len(ks)-1;L=[var[v,x] for x in nb[v]];S=[None]*(k0+1)      # S[j]: at least j among those read so far (one direction)
                for l in L:
                    T=S[:]
                    for j in range(k0,0,-1):
                        t=new();T[j]=t
                        if S[j]: cl.append([-S[j],t])
                        if j==1: cl.append([-l,t])
                        elif S[j-1]: cl.append([-l,-S[j-1],t])
                    S=T
                for k,e in ks: cl.append(e+[-S[k]])
                continue
            for k,e in ks: cl+=[e+[-var[v,x] for x in T] for T in itertools.combinations(nb[v],k)]
        for y in self.B:
            cl.append([-z[y]])
            for c in A: cl.append([var[y,x] for x in C[c]])
        for c in range(1,a+1):
            L=[z[v] for v in C[c]]
            for d in ([d for d in range(1,a+1) if d!=c] if self.ANYACC else range(1,c)):
                for v in C[c]: w=new();L.append(w);cl+=[[-w,-var[v,x]] for x in C[d]]
            cl.append(L)
        if self.ANYACC: cl.append([z[v] for v in range(n) if v not in self.B])
        sat={};satz={}
        for v in range(n):
            if D[v] is None: continue
            E=[var[v,x] for x in nb[v]];w=new();sat[v]=w;atleast(E,D[v],new,cl,w)
            if v not in self.B: w2=new();satz[v]=w2;cl.append([-w,-z[v],w2]);atleast(E,D[v]+1,new,cl,w2)
        for (x,y),v in var.items():
            if x<y and self.N1: cl.append([v]+[sat[q] for q in (x,y) if q in sat])
        one=new();ZV=[v for v in range(n) if v not in self.B]
        for u,v in itertools.combinations(ZV,2): cl.append([-one,-z[u],-z[v]])
        for v in ZV:
            if v in satz: cl.append([one,-z[v],satz[v]])
        self.norm=[[v for v in c if v not in H] for c in C]
        def lex(U_,V_,key):
            """order=... : key vectors of consecutive vertices are lexicographically non-increasing"""
            eq=None
            for f in key:
                p,q=f(U_),f(V_);P=[] if eq is None else [-eq];cl.append(P+[p,-q]);e=new();cl.append(P+[e,p,q]);cl.append(P+[e,-p,-q]);eq=e
        if order in (True,'A'):
            for c,N in enumerate(self.norm):
                if order=='A' and c not in A: continue
                key=[(lambda v:z[v])] if c in A else []
                key+=[(lambda v,x=x:var[v,x]) for x in H if col[x]!=c]
                for u_,v_ in zip(N,N[1:]): lex(u_,v_,key)
        elif order=='B':                                    # all labels in B are fixed: accessible classes sorted by (z, adjacency to all of B)
            for c in A:
                for u_,v_ in zip(self.norm[c],self.norm[c][1:]): lex(u_,v_,[(lambda v:z[v])]+[(lambda v,x=x:var[v,x]) for x in sorted(self.B)])
        elif order:
            # sequence of classes; class k is sorted by (z, adjacency to high vertices, adjacency to normal vertices of earlier classes); the first two classes doubly (rows and columns)
            seq=[0]+[c for c in range(1,p)] if order[0]=='S' else [c for c in range(1,p)]+[0];L=int(order[1:] or 1)
            for i,c in enumerate(seq):
                N=self.norm[c];key=[(lambda v:z[v])] if c in A else []
                key+=[(lambda v,x=x:var[v,x]) for x in H if col[x]!=c]
                prev=seq[max(0,i-L) if False else 0:i][:L] if i else [seq[1]]
                for d in prev: key+=[(lambda v,x=x:var[v,x]) for x in self.norm[d]]
                for u_,v_ in zip(N,N[1:]): lex(u_,v_,key)
        self.cl=cl;self.free=[c for c in range(a+1,p) if not any(col[x]==c for x in H)]
        self.W=sum(w for x,w in zip(H,self.wt) if col[x] in A);self.lazy=[]
    def new(self): self.nv+=1;return self.nv
    # ---- lazy clauses from certificates
    def clauseF(self,v,K):
        c=[-self.z[v]]
        for k in K:
            for x,y in itertools.combinations(k,2):
                if (x,y) in self.var: c.append(self.var[x,y])
        return c
    def clauseS(self,K,cert):
        """K: classes (one of size r+1). cert: list of (class index, 'z', v) or (class index, w, target index), in order of accessibility"""
        c=[]
        for k in K:
            for x,y in itertools.combinations(k,2):
                if (x,y) in self.var: c.append(self.var[x,y])
        for t in cert:
            if t[1]=='z': c.append(-self.z[t[2]])
            else: c+=[self.var[t[1],x] for x in K[t[2]] if (t[1],x) in self.var]
        return c
    def better(self,adj,K,zs,rng):
        """accessible classes of the state K; certificate if better, 'finish' if the big class is accessible"""
        ms=[sum(1<<x for x in k) for k in K];acc={};cert=[];ch=True
        while ch:
            ch=False
            for i,k in enumerate(K):
                if i in acc: continue
                Q=[v for v in k if v in zs]
                if Q: acc[i]=1;cert.append((i,'z',rng.choice(Q)));ch=True;continue
                W=[(v,j) for v in k for j in acc if not adj[v]&ms[j]]
                if W: v,j=rng.choice(W);acc[i]=1;cert.append((i,v,j));ch=True
        return acc,cert
    def images(self,rng,num):
        for j in range(num):
            pm=list(range(self.n))
            if j:
                for N in self.norm:
                    t=N[:];rng.shuffle(t)
                    for x,y in zip(N,t): pm[x]=y
                if len(self.free)>1:
                    q=self.free[:];rng.shuffle(q);p2=list(range(self.n))
                    for c,d in zip(self.free,q):
                        for x,y in zip(self.C[c],self.C[d]): p2[x]=y
                    pm=[p2[x] for x in pm]
            yield pm
    def equi(self,adj,X,b,rng,extra=0):
        """equitable colouring of the set X (bitmask) into b classes of size r+1 with extra=b-1 clique dummies (near-equitable), or exact (extra=0)"""
        n=self.n;arr=(U*32)();out=(U*16)()
        for i in range(n): arr[i]=adj[i]
        k=self.r
        if extra:
            k+=1
            for i in range(extra):
                arr[n+i]=sum(1<<(n+j) for j in range(extra) if j!=i);X|=1<<(n+i)
        if not lib.equi(arr,n+extra,k,X,rng.getrandbits(31),out): return None
        return [[x for x in range(n) if out[i]>>x&1] for i in range(b)]
    def alternatives(self,adj,zs,rng,tries):
        """other states: exchange z in an accessible class with y, or move, then recolour the rest"""
        n,r=self.n,self.r;col=self.col;full=(1<<n)-1;ms=[sum(1<<x for x in c) for c in self.C]
        M=[]
        for c in self.A:
            for y in range(n):
                if col[y]==c: continue
                N=adj[y]&ms[c]
                if bin(N).count('1')==1: M.append((c,N.bit_length()-1,y))
        rng.shuffle(M)
        for c,z,y in M[:tries]:
            V=(ms[c]&~(1<<z))|1<<y
            keep=[d for d in self.A if d!=c and d!=col[y] and rng.random()<.75]
            X=full&~V
            for d in keep: X&=~ms[d]
            b=self.p-1-len(keep)
            K=self.equi(adj,X,b,rng,b-1)
            if K is None: continue
            yield K+[[x for x in range(n) if V>>x&1]]+[self.C[d] for d in keep]
        for _ in range(3):
            K=self.equi(adj,full,self.p,rng,self.p-1)
            if K: yield K
    def run(self,limit,seed=1,images=40,assume=(),pool=(),alt=24,verbose=0):
        rng=random.Random(seed);n,r,var,inv,z=self.n,self.r,self.var,self.inv,self.z;lazy=self.lazy
        s=Cadical153(bootstrap_with=self.cl)
        for l in assume: s.add_clause([l])
        seen=set()
        def add(t):
            key=t[0]+repr(t[1:])
            if key in seen: return
            seen.add(key);c=self.clauseF(t[1],t[2]) if t[0]=='F' else self.clauseS(t[1],t[2]);s.add_clause(c);lazy.append(t)
        for t in pool: add(t)
        t0=time.time();it=0;full=(1<<n)-1;ts=0
        while True:
            t1=time.time();ok=s.solve();ts+=time.time()-t1
            if not ok: return ('UNSAT',it,len(lazy),round(time.time()-t0,1),round(ts,1))
            if time.time()-t0>limit: return ('TIMEOUT',it,len(lazy),round(time.time()-t0,1),round(ts,1))
            M=s.get_model();adj=[0]*n;it+=1
            for v,(x,y) in inv.items():
                if M[v-1]>0: adj[x]|=1<<y;adj[y]|=1<<x
            Zs={v for v in range(n) if M[z[v]-1]>0};f=0
            for v in Zs:
                for rep in range(3):
                    K=self.equi(adj,full&~(1<<v),self.p,rng)
                    if K is None: break
                    f=1
                    for pm in self.images(rng,images): add(('F',pm[v],sorted(sorted(pm[x] for x in k) for k in K)))
            g=0
            for K in self.alternatives(adj,Zs,rng,alt):
                acc,cert=self.better(adj,K,Zs,rng);big=[i for i,k in enumerate(K) if len(k)==r+1][0]
                if big in acc:
                    continue      # then H-v is equitable for some v in Z: found by F
                a2=len(acc);w2=sum(w for x,w in zip(self.H,self.wt) if any(x in K[i] for i in acc))
                if a2>self.a or (a2==self.a and w2>self.W):
                    f=1;g+=1
                    if a2>self.a:   # keep only a shortest prefix with a+1 classes
                        cert=cert[:self.a+1]
                    for pm in self.images(rng,images): add(('S',[sorted(pm[x] for x in k) for k in K],[(t[0],'z',pm[t[2]]) if t[1]=='z' else (t[0],pm[t[1]],t[2]) for t in cert]))
                    if g>=6: break
            if not f: return ('COUNTEREXAMPLE',it,sorted(Zs),[inv[v] for v in inv if M[v-1]>0])
            if verbose and it%verbose==0: print('   ',it,len(lazy),round(time.time()-t0),round(ts),flush=True)
def canon(p,a,hp,same=()):
    """canonical placement: inaccessible classes other than 0 renamed by first use; the high vertices in `same` have equal bounds"""
    best=None
    for perm in itertools.permutations(same) if same else [()]:
        h=list(hp)
        for i,j in zip(same,perm): h[i]=hp[j]
        ren={};o=[]
        for c in h:
            if c>a:
                if c not in ren: ren[c]=a+1+len(ren)
                c=ren[c]
            o.append(c)
        if best is None or tuple(o)<best: best=tuple(o)
    return best
def placements(m,h,same=()):
    return sorted({(a,canon(m-1,a,hp,same)) for a in range(1,m-1) for hp in itertools.product(range(m-1),repeat=h)},key=lambda x:(-x[0],x[1]))

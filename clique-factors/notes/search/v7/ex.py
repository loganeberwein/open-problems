"""Exhaustive check of the rooted statement with h=len(bounds) high vertices, placement by placement.
A counterexample with its state: classes 0 = X_0 (r+1), 1..a accessible of size r, a+1.. of size r not accessible.
Clauses (each holds for every counterexample, after the normalisations N1, N2):
 degree bounds; y in B has a neighbour in each accessible class and is not in Z; class c<=a meets Z or misses-arc to an earlier class;
 every size-r class outside A and X_0 : nothing more (they are not accessible because of the previous clauses);
 lazily: v in Z => some edge lies inside a class of this equitable partition of H-v.
N1 (edge-maximal): adding an edge between different classes that touches B keeps the state, A and Z and creates no colouring; so if u,v are non-adjacent, in different classes, not both in A, one of them has full degree.
N2 (order): normal vertices of a class are interchangeable: sorted by (in Z, adjacency to the distinguished vertices); inaccessible size-r classes without high vertex are interchangeable (used only to multiply clauses)."""
import sys,itertools,random,time,ctypes,os
from pysat.solvers import Cadical153
lib=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'equi.so'));U=ctypes.c_uint32
def atleast(lits,k,new,cl,cond):
    """cond => at least k of lits (sequential counter)"""
    n=len(lits)
    if k<=0: return
    if k>n: cl.append([-cond]);return
    # s[i][j] => at least j among lits[:i]
    s={}
    def S(i,j):
        if j==0: return None
        if j>i: return False
        if (i,j) not in s:
            v=new();s[i,j]=v;a=S(i-1,j);b=S(i-1,j-1);L=[-v]
            if a not in (None,False): L.append(a)
            # v => S(i-1,j) or (lit_i and S(i-1,j-1))
            cl.append(L+[lits[i-1]])
            if b is False: cl.append(L)
            elif b is not None: cl.append(L+[b])
        return s[i,j]
    cl.append([-cond,S(n,k)])
class Case:
    def __init__(self,r,m,a,hp,bounds,maximal=True,order=True):
        self.r,self.m,self.a,self.hp=r,m,a,hp;p=m-1;self.p=p
        C=[list(range(r+1))]+[list(range(r+1+i*r,r+1+(i+1)*r)) for i in range(p-1)];n=p*r+1;self.n=n;self.C=C
        col={v:i for i,c in enumerate(C) for v in c};used=[0]*p;H=[];self.ok=True
        for c in hp:
            if used[c]>=len(C[c]): self.ok=False;return
            H.append(C[c][used[c]]);used[c]+=1
        self.H=H;bd=[m-2]*n
        for x,bb in zip(H,bounds): bd[x]=bb          # None = unlimited
        self.nv=0;new=self.new;self.var=var={};self.inv=inv={};cl=[]
        for x,y in itertools.combinations(range(n),2):
            if col[x]!=col[y]: v=new();var[x,y]=var[y,x]=v;inv[v]=(x,y)
        self.z=z=[new() for _ in range(n)];A=set(range(1,a+1));B=[v for v in range(n) if col[v] not in A];self.B=set(B)
        nb={v:[x for x in range(n) if col[x]!=col[v]] for v in range(n)}
        for v in range(n):
            if bd[v] is None: continue
            for k,extra in ((bd[v]+1,[z[v]]),(bd[v]+2,[])):
                if v in self.B and extra: extra=[];
                if len(nb[v])>=k: cl+= [extra+[-var[v,x] for x in T] for T in itertools.combinations(nb[v],k)] if not(v in self.B and k==bd[v]+2) else []
        for y in B:
            cl.append([-z[y]])
            for c in A: cl.append([var[y,x] for x in C[c]])
        for c in range(1,a+1):
            L=[z[v] for v in C[c]]
            for d in range(1,c):
                for v in C[c]:
                    w=new();L.append(w);cl+=[[-w,-var[v,x]] for x in C[d]]
            cl.append(L)
        if maximal:
            sat={}
            for v in range(n):
                if bd[v] is None or len(nb[v])<=bd[v]: continue
                w=new();sat[v]=w;E=[var[v,x] for x in nb[v]];atleast(E,bd[v],new,cl,w)
                if v not in self.B:
                    w2=new();cl.append([-w,-z[v],w2]);atleast(E,bd[v]+1,new,cl,w2)
            for (x,y),v in var.items():
                if x<y and (x in self.B or y in self.B): cl.append([v]+[sat[q] for q in (x,y) if q in sat])
        self.norm=[[v for v in c if v not in H] for c in C]
        # distinguished vertices: the high ones, and a normal vertex that is the only normal one of its accessible class
        self.D=list(H)+[N[0] for c,N in enumerate(self.norm) if c in A and len(N)==1]
        if order:
            for c,N in enumerate(self.norm):
                key=[(lambda v:z[v])] if c in A else []
                key+=[(lambda v,x=x:var[v,x]) for x in self.D if col[x]!=c]
                for u_,v_ in zip(N,N[1:]):          # key(u) >= key(v) lexicographically
                    eq=None
                    for f in key:
                        P=[] if eq is None else [-eq];cl.append(P+[f(u_),-f(v_)])
                        e=new();cl.append(P+[e,f(u_),f(v_)]);cl.append(P+[e,-f(u_),-f(v_)]);eq=e
        self.cl=cl;self.col=col
        self.free=[c for c in range(a+1,p) if not any(col[x]==c for x in H)]
    def new(self): self.nv+=1;return self.nv
    def cubes(self,split):
        """split on the number of neighbours of the high vertices in each class; with the order this fixes most of their neighbourhoods. returns list of assumption lists"""
        return [[]]
    def run(self,limit,seed=1,images=40,assume=(),log=None):
        rng=random.Random(seed);n,r,var,inv,z=self.n,self.r,self.var,self.inv,self.z
        s=Cadical153(bootstrap_with=self.cl);
        for l in assume: s.add_clause([l])
        t0=time.time();it=0;seen=set();out=(U*8)();arr=(U*n)();self.lazy=[];full=(1<<n)-1
        while s.solve():
            if time.time()-t0>limit: return ('TIMEOUT',it,len(seen),round(time.time()-t0))
            M=s.get_model();adj=[0]*n
            for v,(x,y) in inv.items():
                if M[v-1]>0: adj[x]|=1<<y;adj[y]|=1<<x
            for i in range(n): arr[i]=adj[i]
            Zs=[v for v in range(n) if M[z[v]-1]>0];f=0
            for v in Zs:
                for rep in range(3):
                    if not lib.equi(arr,n,r,full&~(1<<v),rng.getrandbits(31),out): break
                    f=1;K=[[x for x in range(n) if out[i]>>x&1] for i in range(self.p)]
                    for j in range(images):
                        pm=list(range(n))
                        if j:
                            for N in self.norm:
                                t=N[:];rng.shuffle(t)
                                for x,y in zip(N,t): pm[x]=y
                            if len(self.free)>1:
                                q=self.free[:];rng.shuffle(q);p2=list(range(n))
                                for c,d in zip(self.free,q):
                                    for x,y in zip(self.C[c],self.C[d]): p2[x]=y
                                pm=[p2[x] for x in pm]
                        P=(pm[v],tuple(sorted(tuple(sorted(pm[x] for x in k)) for k in K)))
                        if P in seen: continue
                        seen.add(P);c=[-z[P[0]]]+[var[e] for k in P[1] for e in itertools.combinations(k,2) if e in var];s.add_clause(c);self.lazy.append(c)
            if not f: return ('COUNTEREXAMPLE',it,Zs,[inv[v] for v in inv if M[v-1]>0])
            it+=1
            if log and it%200==0: print(log,it,len(seen),round(time.time()-t0),flush=True)
        return ('UNSAT',it,len(seen),round(time.time()-t0))
def bounds3(m): return (2*m-4,2*m-5)

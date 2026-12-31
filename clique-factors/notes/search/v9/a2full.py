"""m=5, a=2, b=2.  Every vertex z of V and W (normal or high) gets a full neighbourhood type in B; rules (R1)-(R8) in the referee's form are applied to each type; (R4) in full.
Type of z: counts per kind of B-vertex.  Kinds: 'ss','sm' isolated normal y solo here and (solo / not solo) in the other class; 'm' isolated normal y not solo here; 'pb' a K2 with both ends at z; 'pe' one end of a K2;
('l',h) leaves of the high h (solo in both classes); h itself (solo here or not, given by the pattern of h).  out: z is an outlet."""
import itertools,functools,sys,pickle
from ortools.sat.python import cp_model
from ta2 import structures,status,sums
D={2:7,3:6,4:5,5:5}
def balanced(adj,free):
    if free<0: return False
    col={};ds=[]
    for u in adj:
        if u in col: continue
        col[u]=1;st=[u];t=1
        while st:
            a=st.pop()
            for b in adj[a]:
                if b not in col: col[b]=-col[a];t+=col[b];st.append(b)
                elif col[b]==col[a]: return False
        ds.append(abs(t))
    return 0 in sums(ds+[1]*free)
class Case:
    def __init__(s,conf,tt,E,leaf,ns,r=None):
        s.conf=conf;s.loc=dict(zip(range(2,2+len(tt)),tt));s.HB=tuple(x for x in s.loc if s.loc[x]=='B');s.E=E;s.leaf=dict(zip(s.HB,leaf)) if not isinstance(leaf,dict) else leaf;s.s=ns;s.big=False
        s.bad=status(s.HB,E,s.leaf,ns);s.cache={}
    def good(s,k):
        if k in ('ss','sm','m'): return not s.bad.get('K1',False)
        if k in ('pb','pe'): return True
        if isinstance(k,tuple): return not s.bad.get(k,False)
        return not s.bad[k]
    def members(s,t):
        """list of (kind,index,name in graph,neighbours in B) of the neighbours of z; t = dict kind->count (high h: 1)"""
        out=[]
        for k,c in t.items():
            for i in range(c):
                if k=='pb': out+=[('pb',(k,i,0)),('pb',(k,i,1))]
                else: out.append((k,(k,i) if k not in s.HB else k))
        return out
    def graph(s,t):
        g={x:set() for x in s.HB}
        for a,b in s.E: g[a].add(b);g[b].add(a)
        for h in s.HB:
            for i in range(s.leaf[h]): g[h].add((('l',h),i));g[(('l',h),i)]={h}
        used=0
        for k,c in t.items():
            for i in range(c):
                if k in ('ss','sm','m'): g[(k,i)]=set();used+=1
                elif k=='pb': g[(k,i,0)]={(k,i,1)};g[(k,i,1)]={(k,i,0)}
                elif k=='pe': g[(k,i)]={('q',i)};g[('q',i)]={(k,i)}
        return g,s.s-used
    def solo(s,k,X,pat): return k in ('ss','sm','pb','pe') or isinstance(k,tuple) or (k in s.HB and pat[k][X]==1)
    def r4(s,t,X,pat):
        """True if two non-adjacent solo neighbours allow the exact exchange"""
        key=(tuple(sorted(t.items(),key=str)),tuple(h for h in s.HB if h in t and pat[h][X]==1))
        if key in s.cache: return s.cache[key]
        g,free=s.graph(t);M=s.members(t);S=[n for k,n in M if s.solo(k,X,pat)];res=False
        for a,b in itertools.combinations(S,2):
            if b in g[a]: continue
            h={u:g[u]-{a,b} for u in g if u not in (a,b)};h['z']=set()
            for k,n in M:
                if n not in (a,b): h['z'].add(n);h[n]=h[n]|{'z'}
            if balanced(h,free): res=True;break
        s.cache[key]=res;return res
    def types(s,X,x,pat,only):
        """legal types of a normal z (x=None) or high x in class X (0=V,1=W); returns list of (t,out,N,spare) ; only: this class has a single outlet (then (R4) is not applied to it)"""
        up=s.conf!='star' and X==0;low=s.conf!='star' and X==1;d=3 if x is None else D[x]-1;kinds=['ss','sm','m','pb','pe']+[('l',h) for h in s.HB if s.leaf[h]]+[h for h in s.HB]
        capk={'ss':s.s,'sm':s.s,'m':s.s,'pb':99,'pe':99};res=[]
        def rec(i,t,n):
            if i==len(kinds): emit(dict(t),n);return
            k=kinds[i];w=2 if k=='pb' else 1;mx=(dmax-n)//w;mx=min(mx,capk[k] if k in capk else (s.leaf[k[1]] if isinstance(k,tuple) else 1))
            for c in range(mx+1):
                if c: t[k]=c
                rec(i+1,t,n+c*w);t.pop(k,None)
        def emit(t,n):
            if sum(t.get(k,0) for k in ('ss','sm','m'))>s.s: return
            S=[k for k in t if s.solo(k,X,pat)];sg=[k for k in S if s.good(k)];M=s.members(t)
            for out in (False,True):
                if out:
                    if sg: continue                                                  # (0.2),(R2)
                    if n>(d if low else d+1): continue                               # W of a chain: not in Z, misses V; otherwise in Z
                    if not only and s.r4(t,X,pat): continue
                    res.append((t,True,n,(d if low else d+1)-n));continue
                # not an outlet
                hit=low                                                              # non-outlet of W hits V
                if not hit and sg:
                    if not up: hit=True                                              # (R2) star
                    else: hit=any(k in ('ss','pb','pe') or isinstance(k,tuple) or (k in s.HB and pat[k][1]==1) for k in sg)   # y solo in W too
                if n+hit>d: continue
                if s.r4(t,X,pat): continue                                           # (R4)
                if x is None:
                    if any(k in s.HB and (not up or pat[k][1]==1) for k in sg): continue   # (R3)
                    # (R5): y1 good, y2 non-adjacent, both solo: only in V of a chain and y1 not solo in W
                    g,_=s.graph(t);SM=[(k,nm) for k,nm in M if s.solo(k,X,pat)];bad5=False
                    for (k1,n1),(k2,n2) in itertools.permutations(SM,2):
                        if n2 in g[n1] or not s.good(k1): continue
                        if up and (k1=='sm' or (k1 in s.HB and pat[k1][1]==2)): continue
                        bad5=True;break
                    if bad5: continue
                res.append((t,False,n,d-n))
        dmax=d+1;rec(0,{},0);return res
    def solve(s,r=None,cap=40,tl=60,want=None,rmin=2):
        """max r (or feasibility of want) over all patterns"""
        best=0;HV={0:[x for x in s.loc if s.loc[x]=='V'],1:[x for x in s.loc if s.loc[x]=='W']};wit=None
        for pt in itertools.product(((1,1),(1,2),(2,1),(2,2)),repeat=len(s.HB)):
            pat=dict(zip(s.HB,pt))
            if any(sum(pat[h])+s.leaf[h]+sum(h in e for e in s.E)>D[h]-1 for h in s.HB): continue
            for only in itertools.product((True,False),repeat=2):
                M=cp_model.CpModel();N=lambda hi=4*cap:M.NewIntVar(0,hi,'');R=M.NewIntVar(rmin,cap,'r');q=N();ss,sm,ms=N(),N(),N();ok=True;edges=[];inc=[{},{}];nonP=[]
                if s.big: M.Add(ss+sm+ms>=s.s)
                else: M.Add(ss+sm+ms==s.s)
                M.Add(ss+sm+ms+2*q+sum(s.leaf[h]+1 for h in s.HB)==2*R+1)
                keep=[]
                for X in (0,1):
                    T=s.types(X,None,pat,only[X]);V=[(N(),t) for t in T];L=[(v,t,None) for v,t in V]
                    for x in HV[X]:
                        Tx=s.types(X,x,pat,only[X])
                        if not Tx: ok=False;break
                        vs=[M.NewBoolVar('') for _ in Tx];M.AddExactlyOne(vs);L+=[(v,t,x) for v,t in zip(vs,Tx)]
                    if not ok: break
                    M.Add(sum(v for v,t,x in L)==R);o=sum(v for v,t,x in L if t[1])
                    if only[X]: M.Add(o==1)
                    else: M.Add(o>=2)
                    cnt=lambda k:sum(v*t[0].get(k,0) for v,t,x in L if t[0].get(k,0))
                    M.Add(cnt('ss')==ss);M.Add(cnt('sm')==(sm if X==0 else ms));M.Add(cnt('m')==2*(ms if X==0 else sm));M.Add(2*cnt('pb')+cnt('pe')==2*q)
                    for h in s.HB:
                        if s.leaf[h]: M.Add(cnt(('l',h))==s.leaf[h])
                        kx=N(9);M.Add(cnt(h)==kx);inc[X][h]=kx
                        M.Add(kx==1) if pat[h][X]==1 else M.Add(kx>=2)
                    nonP.append(sum(v*t[0].get('pb',0) for v,t,x in L if t[0].get('pb',0) and x!=2))
                    if s.conf!='star': edges.append((o,L))
                    keep.append(L)
                if not ok: continue
                for h in s.HB: M.Add(inc[0][h]+inc[1][h]+s.leaf[h]+sum(h in e for e in s.E)<=D[h]-1)
                (M.Add(nonP[0]+nonP[1]<=q) if getattr(s,'K',True) else 0)                                              # (R6): both ends at v and both ends at w only if x_2 is v or w
                if s.conf!='star': M.Add(sum(v*t[3] for v,t,x in edges[0][1])>=R-edges[1][0])   # (R7)
                if want: M.Add(R==want)
                M.Maximize(R);S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=tl;c=S.Solve(M)
                if c==3: continue
                v=int(round(S.BestObjectiveBound()))
                if v>best:
                    best=v;wit=(pat,only,S.Value(R) if c in (2,4) else None,[[(S.Value(a),t[0],'out' if t[1] else '',x) for a,t,x in L if S.Value(a)] for L in keep] if c in (2,4) else None)
        return best,wit
def job(x):
    conf,tt,E,lf,s,old=x;C=Case(conf,tt,E,lf,s);C.big=s>=13;return x,C.solve()
if __name__=="__main__":
    from multiprocessing import Pool
    from collections import Counter
    R=pickle.load(open('l9.pkl','rb'))
    with Pool(2) as P: O=P.map(job,R,chunksize=1)
    print(Counter((x[5],b) for x,(b,w) in O));print('structures with r>=5:',sum(b>=5 for x,(b,w) in O))
    for x,(b,w) in sorted(O,key=lambda o:-o[1][0])[:6]: print(x,b,w)
    pickle.dump(O,open('a2full.pkl','wb'))

"""Refined version: m=5, alpha=3, b=2, state with (a, weight of accessible high vertices) best.  H[B] is bipartite: components K1 (s of them), K2 (q), and components with high vertices.
We enumerate the part of H[B] at the high vertices exactly: set HB, edges among HB (forest or even cycle -> bipartite), number of leaves of each.
From this and s the bad vertices are computed exactly: v is bad iff H[B-v] has no 2-colouring with equal classes (subset sums of component imbalances).
Facts used (see the text): good z-partners hit all; good high x of B is not solo at a normal vertex (except upper class of a chain and then multi below); S_z of a normal z contains no two
non-adjacent vertices one of which is good; Lemma K+; for a high vertex z of A: exact(z) below."""
import itertools,sys,functools
from ortools.sat.python import cp_model
D={2:7,3:6,4:5,5:5}
def comps(HB,E,leaf):
    """list of (sideA vertices, sideB vertices) of components containing high vertices; None if not bipartite"""
    col={};out=[]
    for x in HB:
        if x in col: continue
        col[x]=0;st=[x];S=[[x],[]]
        while st:
            u=st.pop()
            for a,b in E:
                w=b if a==u else a if b==u else None
                if w is None: continue
                if w not in col: col[w]=1-col[u];S[col[w]].append(w);st.append(w)
                elif col[w]==col[u]: return None
        for u in S[0]+S[1]: S[1-col[u]]+= [('l',u)]*leaf[u] if False else []
        A,B=list(S[0]),list(S[1])
        for u in S[0]: B+=[('l',u,i) for i in range(leaf[u])]
        for u in S[1]: A+=[('l',u,i) for i in range(leaf[u])]
        out.append((A,B))
    return out
def sums(ds):
    s={0}
    for d in ds: s={a+d for a in s}|{a-d for a in s}
    return s
def imb(HB,E,leaf,s,remove=None):
    """imbalances after removing one vertex: remove in {None,'K1','K2',x,('l',x)}"""
    if remove=='K1': c=comps(HB,E,leaf);return [abs(len(a)-len(b)) for a,b in c]+[1]*(s-1)
    if remove=='K2': c=comps(HB,E,leaf);return [abs(len(a)-len(b)) for a,b in c]+[1]*(s+1)
    if remove is None: c=comps(HB,E,leaf);return [abs(len(a)-len(b)) for a,b in c]+[1]*s
    if isinstance(remove,tuple):
        l=dict(leaf);l[remove[1]]-=1;c=comps(HB,E,l);return [abs(len(a)-len(b)) for a,b in c]+[1]*s
    H=[x for x in HB if x!=remove];E2=[e for e in E if remove not in e];c=comps(H,E2,leaf);return [abs(len(a)-len(b)) for a,b in c]+[1]*(s+leaf[remove])
def structures(HB):
    for k in range(len(HB)*(len(HB)-1)//2+1):
        for E in itertools.combinations(list(itertools.combinations(HB,2)),k):
            for l in itertools.product(*[range(D[x]-3+1) for x in HB]):
                leaf=dict(zip(HB,l))
                if any(leaf[x]+sum(x in e for e in E)>D[x]-3 for x in HB): continue
                if comps(HB,E,leaf) is None: continue
                yield E,leaf
SMAX=12
def status(HB,E,leaf,s):
    if 1 not in sums(imb(HB,E,leaf,s)): return None
    bad={}
    if s: bad['K1']=0 not in sums(imb(HB,E,leaf,s,'K1'))
    for x in HB:
        bad[x]=0 not in sums(imb(HB,E,leaf,s,x))
        if leaf[x]: bad['l',x]=0 not in sums(imb(HB,E,leaf,s,('l',x)))
    return bad
def model(loc,conf,E,leaf,s,big,bad,cap=60,free=lambda x:True):
    """s: exact number of singles, or minimum if big. free(x): S_x of the accessible high x may be a non-clique"""
    M=cp_model.CpModel();cnt=[0]
    def N(hi=4*cap): cnt[0]+=1;return M.NewIntVar(0,hi,f'v{cnt[0]}')
    r=M.NewIntVar(2,cap,'r');HV={c:[x for x in loc if loc[x]==c] for c in 'VW'};HB=[x for x in loc if loc[x]=='B']
    one={c:['n']+HV[c] for c in 'VW'};use={x:[] for x in HV['V']+HV['W']};solo={x:[] for x in use};soloS={x:[] for x in use};shared={x:[] for x in use}
    slots={c:[] for c in 'VW'};share={c:[] for c in 'VW'};car={c:[] for c in 'VW'};badcar={c:[] for c in 'VW'};miss={c:[] for c in 'VW'}
    dl={'n':1,2:4,3:3,4:2,5:2}
    def put(c,w,v,isbad=False,othermulti=False):
        if w=='n':
            car[c].append(v)
            if isbad: badcar[c].append(v)
            if othermulti: miss[c].append(v)
        else: use[w].append(v);solo[w].append(v);soloS[w].append(v)
    def multi(c,t,v):
        for w in t: (slots[c] if w=='n' else use[w]).append(v)
    side={c:[('sh',a) for a in one[c]]+[('sp',a,b) for a,b in itertools.combinations_with_replacement(one[c],2) if not(a==b!='n')] for c in 'VW'}
    q=[]
    for a in side['V']:
        for b in side['W']:
            if a[0]=='sh' and b[0]=='sh' and dl[a[1]]+dl[b[1]]<=4: continue
            v=N();q.append(v)
            for c,t in (('V',a),('W',b)):
                if t[0]=='sh':
                    if t[1]=='n': share[c].append(v)
                    else: use[t[1]].append(2*v);solo[t[1]].append(2*v);shared[t[1]].append(v)
                else:
                    for w in t[1:]: put(c,w,v)
    mult={c:[t for t in itertools.combinations_with_replacement(one[c],2) if not(t[0]==t[1]!='n')] for c in 'VW'}
    sg=[];bk=bad.get('K1',False)
    for a in one['V']:
        for b in one['W']: v=N();sg.append(v);put('V',a,v,bk);put('W',b,v,bk)
        for t in mult['W']: v=N();sg.append(v);put('V',a,v,bk,True);multi('W',t,v)
    for b in one['W']:
        for t in mult['V']: v=N();sg.append(v);put('W',b,v,bk,True);multi('V',t,v)
    for x in HB:
        bl=bad.get(('l',x),False);L=[]
        for a in one['V']:
            for b in one['W']: v=N(8);L.append(v);put('V',a,v,bl);put('W',b,v,bl)
        M.Add(sum(L)==leaf[x]);k={};isn={};ism={}
        for c in 'VW':
            pr={w:M.NewBoolVar('') for w in HV[c]};kn=N(7);k[c]=kn+sum(pr.values());M.Add(k[c]>=1)
            m=M.NewBoolVar('');M.Add(k[c]>=2).OnlyEnforceIf(m);M.Add(k[c]==1).OnlyEnforceIf(m.Not());ism[c]=m
            z=M.NewBoolVar('');M.Add(kn==1).OnlyEnforceIf(z);M.AddImplication(z,m.Not());M.Add(kn==0).OnlyEnforceIf([z.Not(),m.Not()]);isn[c]=z
            sl=N(7);M.Add(sl==kn).OnlyEnforceIf(m);M.Add(sl==0).OnlyEnforceIf(m.Not());slots[c].append(sl)
            car[c].append(z)
            if bad[x]: badcar[c].append(z)
            for w in pr:
                use[w].append(pr[w]);t=M.NewBoolVar('');M.AddBoolAnd([pr[w],m.Not()]).OnlyEnforceIf(t);M.AddBoolOr([t,m,pr[w].Not()]);solo[w].append(t);soloS[w].append(t)
        if not bad[x]:
            for c,o in (('V','W'),('W','V')):
                up=conf!='star' and c=='V'
                if up: M.AddImplication(isn[c],ism[o])
                else: M.Add(isn[c]==0)
        # chain, solo above with miss: allowed extra slot
        t=M.NewBoolVar('');M.AddBoolAnd([isn['V'],ism['W']]).OnlyEnforceIf(t);miss['V'].append(t)
        M.Add(1+k['V']+k['W']+leaf[x]+sum(x in e for e in E)<=D[x])
    S=sum(sg)
    if big: M.Add(S>=s)
    else: M.Add(S==s)
    M.Add(S+2*sum(q)+sum(leaf[x]+1 for x in HB)==2*r+1)
    for c in 'VW':
        top=conf=='star' or c=='V';up=conf!='star' and c=='V';P=N();one1=N();ns=N();two=N();e2=N();e3=N()
        M.Add(P==(sum(share[c]) if share[c] else 0));M.Add(2*two<=(sum(badcar[c]) if badcar[c] else 0));M.Add(one1==sum(car[c])-two)
        M.Add(P+one1+ns+len(HV[c])==r)
        M.Add(e2<=(sum(miss[c]) if up else 0));M.Add(e3<=(sum(badcar[c]) if badcar[c] else 0))
        M.Add(sum(slots[c])<=one1+e2+3*e3+(4 if top else 3)*ns-0)
        M.Add(ns+len(HV[c])>=1)
        for x in HV[c]:
            U_=sum(use[x]);So=sum(solo[x]);M.Add(U_<=D[x]-(0 if top else 1))
            anybad=any(bad.values())
            if not anybad:
                b0=M.NewBoolVar('');M.Add(So==0).OnlyEnforceIf(b0.Not());M.Add(U_<=D[x]-(1 if up else 2)).OnlyEnforceIf(b0)
                if not free(x):
                    b1=M.NewBoolVar('');M.Add(sum(soloS[x])==0).OnlyEnforceIf(b1);M.Add(sum(shared[x])<=1).OnlyEnforceIf(b1)
                    M.Add(sum(shared[x])==0).OnlyEnforceIf(b1.Not());M.Add(sum(soloS[x])<=1).OnlyEnforceIf(b1.Not())
    return M,r
def solve(*a,**k):
    M,r=model(*a,**k);M.Maximize(r);S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=k.pop('tl',30) if 'tl' in k else 30
    st=S.Solve(M);return 0 if st==3 else int(S.BestObjectiveBound())
def job(t):
    conf,tt=t;loc=dict(zip((2,3,4,5),tt));HB=[x for x in loc if loc[x]=='B'];res={}
    for E,leaf in structures(HB):
        for s in range(0,SMAX+1):
            st=status(HB,E,leaf,s)
            if st is None: continue
            big=s>=SMAX-1
            if big: assert not any(st.values())
            free=(lambda x:False) if not HB else (lambda x:True)
            m=solve(loc,conf,E,leaf,s,big,st,free=free);res[(E,tuple(leaf.values()),s,tuple(k for k in st if st[k]))]=m
    return conf,''.join(tt),max(res.values()) if res else 0,len(res),sorted(res.items(),key=lambda z:-z[1])[:2]
if __name__=="__main__":
    from multiprocessing import Pool
    J=[(c,t) for c in ('star','WV') for t in itertools.product('VWB',repeat=4) if t[2]<=t[3] and t.count('B')<=int(sys.argv[1])]
    with Pool(2) as P:
        for x in P.imap(job,J): print(*x,flush=True)

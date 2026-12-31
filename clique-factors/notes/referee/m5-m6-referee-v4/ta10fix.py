"""As ta2.py, but the neighbourhood in B of every accessible high vertex x is restricted by an exact table.
Neighbourhood type of x: (k1s,k1m,sh,en, (leaf_h, st_h) for h in HB): numbers of K1-neighbours that are solo / not solo, of K2 with both ends adjacent, of K2 with one end adjacent
(ends of pairs are always solo), of leaves of h adjacent (always solo), st_h = 0 not adjacent, 1 adjacent not solo, 2 adjacent and solo.
Type forbidden if two non-adjacent y1,y2 in S_x exist such that H[B-y1-y2+x] has a 2-colouring with equal classes: exchange x and the outlet vertex for y1,y2 (exact exchange, no goodness needed).
The same test for a normal vertex solo for two vertices."""
import itertools,sys,functools
from ortools.sat.python import cp_model
import ta2
from ta2 import comps,sums,structures,status,imb
D={2:7,3:6,4:5,5:5}
def balanced(adj,free1):
    """graph adj (dict), plus free1 further isolated vertices: 2-colouring with equal classes?"""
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
    return 0 in sums(ds+[1]*free1)
def hgraph(HB,E,leaf):
    g={}
    for x in HB: g[x]=set()
    for a,b in E: g[a].add(b);g[b].add(a)
    for x in HB:
        for i in range(leaf[x]): g[x].add(('l',x,i));g[('l',x,i)]={x}
    return g
def finishes(HB,E,leaf,s,t):
    """is there a finishing pair for type t"""
    k1s,k1m,sh,en,hh=t;g=hgraph(HB,E,leaf);z='z';g[z]=set();S=[]
    def con(v): g[z].add(v);g[v].add(z)
    for i in range(k1s): g['s',i]=set();con(('s',i));S.append(('s',i))
    for i in range(k1m): g['m',i]=set();con(('m',i))
    for i in range(sh): g['p',i,0]={('p',i,1)};g['p',i,1]={('p',i,0)};con(('p',i,0));con(('p',i,1));S+=[('p',i,0),('p',i,1)]
    for i in range(en): g['e',i,0]={('e',i,1)};g['e',i,1]={('e',i,0)};con(('e',i,0));S.append(('e',i,0))
    for x,(l,st) in zip(HB,hh):
        for i in range(l): con(('l',x,i));S.append(('l',x,i))
        if st: con(x)
        if st==2: S.append(x)
    f=s-k1s-k1m;red=[]
    for a,b in itertools.combinations(S,2):
        ty=lambda v:v if v in HB else (v[0] if v[0] in 'se' else v[:2] if v[0]=='p' else v[:2]);k=(ty(a),ty(b))
        if b in g[a] or k in red: continue
        red.append(k);h={u:g[u]-{a,b} for u in g if u not in (a,b)}
        if balanced(h,f): return True
    return False
@functools.lru_cache(None)
def table(HB,E,leafs,s,cap):
    leaf=dict(zip(HB,leafs));out=[]
    for k1s in range(min(cap,s)+1):
        for k1m in range(min(cap,s)-k1s+1):
            for sh in range((cap-k1s-k1m)//2+1):
                for en in range(cap-k1s-k1m-2*sh+1):
                    rest=cap-k1s-k1m-2*sh-en
                    for hh in itertools.product(*[[(l,st) for l in range(leaf[x]+1) for st in (0,1,2)] for x in HB]):
                        if sum(l+(st>0) for l,st in hh)>rest: continue
                        t=(k1s,k1m,sh,en,hh)
                        if finishes(HB,E,leaf,s,t): continue
                        out.append((k1s,k1m,sh,en)+tuple(v for h in hh for v in h))
    return out
def soletab(HB,E,lf,s,cap,bad):
    """types of a high vertex that is the only outlet vertex of its class: it is solo only for bad vertices; nothing else assumed"""
    out=[]
    for k1s in range(min(cap,s)+1 if bad.get('K1') else 1):
        for k1m in range(min(cap,s)-k1s+1):
            for hh in itertools.product(*[[(l,st) for l in range(lf[i]+1 if bad.get(('l',x)) else 1) for st in ((0,1,2) if bad[x] else (0,1))] for i,x in enumerate(HB)]):
                if k1s+k1m+sum(l+(st>0) for l,st in hh)<=cap: out.append((k1s,k1m,0,0)+tuple(v for h in hh for v in h)+(1,))
    return out
def twobad(HB,E,leaf,s,cap):
    """may a normal vertex with at most cap neighbours be solo for two non-adjacent vertices?"""
    for t in table(HB,E,tuple(leaf[x] for x in HB),s,cap):
        n=t[0]+2*t[2]+t[3];h=t[4:];n+=sum(h[i]+(h[i+1]==2) for i in range(0,len(h),2))
        edge=any(h[2*i]>=1 and h[2*i+1]==2 for i in range(len(HB)))
        if n>2 or (n==2 and t[2]==0 and not edge and not any(True for a,b in E if h[2*HB.index(a)+1]==2==h[2*HB.index(b)+1])): return True
    return False
@functools.lru_cache(None)
def _exists(HB,E,lf,s):
    for t in table(HB,E,lf,s,3):
        S=['n']*t[0]+[x for i,x in enumerate(HB) if t[4+2*i+1]==2]
        if any(not(a!='n' and b!='n' and ((a,b) in E or (b,a) in E)) for a,b in itertools.combinations(S,2)): return True
    return False
def exists(HB,E,leaf,s): return _exists(HB,E,tuple(leaf[x] for x in HB),s)
def model(loc,conf,E,leaf,s,big,bad,cap=60):
    M=cp_model.CpModel();N=lambda hi=4*cap:M.NewIntVar(0,hi,'')
    r=M.NewIntVar(2,cap,'r');HV={c:[x for x in loc if loc[x]==c] for c in 'VW'};HB=tuple(x for x in loc if loc[x]=='B')
    one={c:['n']+HV[c] for c in 'VW'};A=HV['V']+HV['W'];K={x:{'k1s':[],'k1m':[],'sh':[],'en':[],**{('l',h):[] for h in HB}} for x in A};sts={}
    slots={c:[] for c in 'VW'};share={c:[] for c in 'VW'};car={c:[] for c in 'VW'};badcar={c:[] for c in 'VW'};miss={c:[] for c in 'VW'};soloTop={x:[] for x in A};solN={c:[] for c in 'VW'};gm={c:[] for c in 'VW'};lfn={c:[] for c in 'VW'}
    dl={'n':1,**{x:D[x]-3 for x in D}}
    def put(c,w,v,kind,isbad=False,om=False):
        if w=='n':
            car[c].append(v)
            if isbad: badcar[c].append(v)
            if om: miss[c].append(v)
            if om and c=='V' and conf!='star' and not isbad: gm[c].append(v)      # good, solo here, not solo in W
            if isinstance(kind,tuple): lfn[c].append(v)                             # leaf solo at a normal vertex
        else:
            K[w][kind].append(v)
            if not om: soloTop[w].append(v)
    def multi(c,t,v):
        for w in t:
            if w=='n': slots[c].append(v)
            else: K[w]['k1m'].append(v)
    side={c:[('sh',a) for a in one[c]]+[('sp',a,b) for a,b in itertools.combinations_with_replacement(one[c],2) if not(a==b!='n')] for c in 'VW'};q=[]
    for a in side['V']:
        for b in side['W']:
            if a[0]=='sh' and b[0]=='sh' and max(dl[a[1]],dl[b[1]])<4 and min(dl[a[1]],dl[b[1]])<3: continue   # (R6): finish unless one count >=4 or both >=3
            v=N();q.append(v)
            for c,t in (('V',a),('W',b)):
                if t[0]=='sh':
                    if t[1]=='n': share[c].append(v)
                    else: K[t[1]]['sh'].append(v);soloTop[t[1]].append(v)
                else:
                    for w in t[1:]: put(c,w,v,'en')
    mult={c:[t for t in itertools.combinations_with_replacement(one[c],2) if not(t[0]==t[1]!='n')] for c in 'VW'};sg=[];bk=bad.get('K1',False)
    for a in one['V']:
        for b in one['W']: v=N();sg.append(v);put('V',a,v,'k1s',bk);put('W',b,v,'k1s',bk)
        for t in mult['W']: v=N();sg.append(v);put('V',a,v,'k1s',bk,True);multi('W',t,v)
    for b in one['W']:
        for t in mult['V']: v=N();sg.append(v);put('W',b,v,'k1s',bk,True);multi('V',t,v)
    for x in HB:
        bl=bad.get(('l',x),False);L=[]
        for a in one['V']:
            for b in one['W']: v=N(8);L.append(v);put('V',a,v,('l',x),bl);put('W',b,v,('l',x),bl)
        M.Add(sum(L)==leaf[x]);k={};isn={};ism={}
        for c in 'VW':
            pr={w:M.NewBoolVar('') for w in HV[c]};kn=N(7);k[c]=kn+sum(pr.values());M.Add(k[c]>=1)
            m=M.NewBoolVar('');M.Add(k[c]>=2).OnlyEnforceIf(m);M.Add(k[c]==1).OnlyEnforceIf(m.Not());ism[c]=m
            z=M.NewBoolVar('');M.Add(kn==1).OnlyEnforceIf(z);M.AddImplication(z,m.Not());M.Add(kn==0).OnlyEnforceIf([z.Not(),m.Not()]);isn[c]=z
            sl=N(7);M.Add(sl==kn).OnlyEnforceIf(m);M.Add(sl==0).OnlyEnforceIf(m.Not());slots[c].append(sl);car[c].append(z);solN[c].append(z)
            if bad[x]: badcar[c].append(z)
            for w in pr:
                st=M.NewIntVar(0,2,'');sts[w,x]=st;M.Add(st==0).OnlyEnforceIf(pr[w].Not());M.Add(st==1).OnlyEnforceIf([pr[w],m]);M.Add(st==2).OnlyEnforceIf([pr[w],m.Not()])
        if not bad[x]:
            for c,o in (('V','W'),('W','V')):
                if conf!='star' and c=='V': M.AddImplication(isn[c],ism[o])
                else: M.Add(isn[c]==0)
        t=M.NewBoolVar('');M.AddBoolAnd([isn['V'],ism['W']]).OnlyEnforceIf(t);miss['V'].append(t)
        if conf!='star' and not bad[x]: gm['V'].append(t)
        M.Add(1+k['V']+k['W']+leaf[x]+sum(x in e for e in E)<=D[x])
    S=sum(sg);M.Add(S>=s) if big else M.Add(S==s)
    M.Add(S+2*sum(q)+sum(leaf[x]+1 for x in HB)==2*r+1)
    lf=tuple(leaf[x] for x in HB);anybad=any(bad.values())
    info={}
    for c in 'VW':
        top=conf=='star' or c=='V';up=conf!='star' and c=='V';P=N();one1=N();ns=N();two=N();e2=N();e3=N()
        tb=anybad and twobad(HB,E,leaf,s,4 if top else 3)
        M.Add(P==(sum(share[c]) if share[c] else 0));sole={x:M.NewBoolVar('') for x in HV[c]};on=M.NewBoolVar('');M.Add(on+sum(sole.values())<=1);mg=N()
        if not anybad:
            M.Add(on==0)
            if up and miss[c] and exists(HB,E,leaf,s): M.Add(3*two<=2*sum(miss[c]))
            else: M.Add(two==0)
        elif tb: mc=badcar[c]+gm[c];M.Add(4*two<=3*sum(mc) if mc else two==0)
        else: M.Add(two<=3*on)
        M.Add(mg<=(sum(solN[c]) if solN[c] else 0));M.Add(one1==sum(car[c])-two-mg)
        NE=sum(car[c])-sum(badcar[c])-sum(gm[c]);M.Add(one1>=NE);M.Add(two<=(3 if anybad else 2)*(one1-NE))      # (ii)
        M.Add(2*mg<=sum(solN[c])+sum(lfn[c]))                                                                   # (iii)
        oh=[]
        M.Add(P+one1+ns+len(HV[c])==r);M.Add(e2<=(sum(miss[c]) if up else 0));M.Add(e3<=(sum(badcar[c]) if badcar[c] else 0))
        outs=N();bc=sum(badcar[c]) if badcar[c] else 0;bo=N();M.Add(bo<=bc);M.Add(bo<=one1-NE);M.Add(outs<=ns+bo);M.Add(e2+e3<=one1);M.Add(sum(slots[c])+two+mg<=one1+e2+(2*e3 if top else 0)+(4*ns if top else 2*ns+outs))   # (iv),(vi)
        info[c]=[P,one1,ns,sum(car[c]) if car[c] else 0,outs,[],[],bc,[]]
        for x in HV[c]:
            capx=D[x]-(0 if top else 1);T=table(HB,E,lf,s,capx);vec=[]
            for kk in ('k1s','k1m','sh','en'):
                v=N(capx);M.Add(v==(sum(K[x][kk]) if K[x][kk] else 0));vec.append(v)
            for h in HB:
                v=N(capx);M.Add(v==(sum(K[x]['l',h]) if K[x]['l',h] else 0));vec+=[v,sts[x,h]]
            M.AddAllowedAssignments(vec+[sole[x]],[t+(0,) for t in T]+(soletab(HB,E,lf,s,capx,bad) if anybad else []));U=vec[0]+vec[1]+2*vec[2]+vec[3]+sum(vec[4::2])
            for h in HB:
                p=M.NewBoolVar('');M.Add(sts[x,h]>=1).OnlyEnforceIf(p);M.Add(sts[x,h]==0).OnlyEnforceIf(p.Not());U=U+p
            M.Add(U<=capx)
            ox=M.NewBoolVar('')
            if not top: M.Add(U<=capx-1+ox)
            info[c][5].append(ox);info[c][6].append(U)
            anyS=vec[2]+vec[3]+(0 if bad.get('K1') else vec[0])
            for i,h in enumerate(HB):
                if not bad.get(('l',h)): anyS=anyS+vec[4+2*i]
            b0=M.NewBoolVar('');M.Add(anyS==0).OnlyEnforceIf(b0.Not());M.Add(U<=D[x]-(1 if up else 2)).OnlyEnforceIf(b0)
            M.AddImplication(ox,b0.Not());oh.append(b0.Not());info[c][8].append(b0)                     # (v)
            for h in HB:
                if not bad[h]: M.Add(sts[x,h]<=1).OnlyEnforceIf(b0.Not())
            if not anybad and up and soloTop[x]:
                b1=M.NewBoolVar('');M.Add(sum(soloTop[x])==0).OnlyEnforceIf(b1.Not());M.Add(U<=D[x]-2).OnlyEnforceIf(b1)
        jj=N(4);jb=M.NewBoolVar('');M.Add(jj>=1).OnlyEnforceIf(jb);M.Add(jj<=bc);M.Add(bo>=1).OnlyEnforceIf(jb);(M.Add(4*(two-jj+1)<=3*(sum(badcar[c])+sum(gm[c])-jj)).OnlyEnforceIf(jb) if tb else None);M.Add(ns+sum(oh)+jb>=1)                                                                        # (v),(vi): an outlet exists
    if conf!='star':
        P,o1,ns,cr,_,_,us,bc,bz=info['V'];outs=info['W'][4]+sum(info['W'][5]);evw=N()
        M.Add(evw>=r-outs);M.Add(3*P+3*o1+4*ns+bc+sum(D[x] for x in HV['V'])-sum(bz)>=2*P+cr+sum(slots['V'])+sum(us)+evw)
    return M,r
TL=20
def solve(*a,tl=TL,cap=60):
    M,r=model(*a,cap=cap);M.Maximize(r);S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=tl
    st=S.Solve(M);return 0 if st==3 else int(S.BestObjectiveBound())
SMAX=14
def one(t):
    conf,tt,E,leaf,s=t;loc=dict(zip((2,3,4,5),tt));HB=tuple(x for x in loc if loc[x]=='B');st=status(HB,E,leaf,s)
    if st is None: return t,None
    big=s>=SMAX-1
    if big: assert not any(st.values())
    return t,solve(loc,conf,E,leaf,s,big,st)
def job(t):
    """is r>=5 (up to CAP) possible?"""
    conf,tt,E,leaf,s=t;loc=dict(zip((2,3,4,5),tt));HB=tuple(x for x in loc if loc[x]=='B');st=status(HB,E,leaf,s)
    if st is None: return t,None
    M,r=model(loc,conf,E,leaf,s,s>=SMAX-1,st,cap=CAP);M.Add(r>=5);S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=60;return t,S.Solve(M)
CAP=1000
if __name__=="__main__":
    from multiprocessing import Pool
    from collections import Counter
    import random,time,pickle
    J=[(c,''.join(t),E,leaf,s) for c in ('star','WV') for t in itertools.product('VWB',repeat=4) if t[2]<=t[3] for E,leaf in structures(tuple(x for x,q in zip((2,3,4,5),t) if q=='B')) for s in range(SMAX+1)]
    random.Random(1).shuffle(J);T=time.time();c=Counter();bad=[]
    with Pool(2) as P:
        for i,(t,v) in enumerate(P.imap_unordered(job,J,chunksize=40)):
            if v is None: c['no near-equitable 2-colouring']+=1;continue
            c[{3:'r>=5 impossible',2:'r>=5 POSSIBLE',4:'r>=5 POSSIBLE'}.get(v,'undecided')]+=1
            if v!=3: bad.append(t)
            if i%8000==0: print(i,len(J),round(time.time()-T),dict(c),flush=True)
    print('structures',sum(c.values())-c['no near-equitable 2-colouring'],dict(c),'CAP',CAP,round(time.time()-T));print(bad[:10]);pickle.dump(bad,open('ta10fix_open.pkl','wb'))

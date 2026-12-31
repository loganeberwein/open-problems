"""m=5, two accessible classes V,W (alpha=3, b=2), any number of high vertices: relaxation by vertex types, r free. Maximise r for every distribution of x2..x5 over V, W, B.
D = d^+ bounds 7,6,5,5; normal 4.  y in B normal: 1+nV+nW+e<=4.
components of H[B] without high vertex: single K1 (count s), pair K2 (count q).  'leaf': normal y with e=1 whose neighbour is a high vertex of B.
regimes: good=True: s >= delta+3 where delta bounds the total imbalance of the components with high vertices: then every y is good.
         good=False: s <= delta+2; singles, leaves and high y may be bad; members of pairs are always good."""
import itertools,sys
from ortools.sat.python import cp_model
D={2:7,3:6,4:5,5:5}
def model(loc,conf,good,rmin=2,cap=400,extra=True):
    M=cp_model.CpModel();N=lambda n,hi=4*cap:M.NewIntVar(0,hi,n);r=M.NewIntVar(rmin,cap,'r')
    HV={'V':[x for x in loc if loc[x]=='V'],'W':[x for x in loc if loc[x]=='W']};HB=[x for x in loc if loc[x]=='B']
    one={s:['n']+HV[s] for s in 'VW'}                                   # who is the single neighbour: a normal vertex or a given high one
    soloN={s:[] for s in 'VW'}                                          # y's with a normal partner, by kind
    use={x:[] for x in HV['V']+HV['W']};solo={x:[] for x in use};slots={'V':[],'W':[]}
    share={'V':[],'W':[]};splitN={'V':[],'W':[]}
    # pairs {y,y'}: for each side either shared by one vertex or split
    side={s:[('sh',a) for a in one[s]]+[('sp',a,b) for a,b in itertools.combinations_with_replacement(one[s],2) if not(a==b!='n')] for s in 'VW'}
    q=[]
    dl={ 'n':1,2:4,3:3,4:2,5:2}                                         # edges leaving {y,y',z,w} at z resp. w (d_H minus 2), outside Z; normal: 3-2
    for a in side['V']:
        for b in side['W']:
            if a[0]=='sh' and b[0]=='sh' and dl[a[1]]+dl[b[1]]<=4: continue   # Lemma K+: y,y' have no leaving edge; at most 4 leaving edges, none with all 4 unless it is x2 (then the sum is >4)
            v=N(f'q{a}{b}');q.append(v)
            for s,t in (('V',a),('W',b)):
                if t[0]=='sh':
                    if t[1]=='n': share[s].append(v)
                    else: use[t[1]].append(2*v);solo[t[1]].append(2*v)
                else:
                    for w in t[1:]:
                        if w=='n': splitN[s].append(v)
                        else: use[w].append(v);solo[w].append(v)
    # singles
    sg=[];missN={'V':[],'W':[]}  # singles solo in s with normal partner, multi on the other side
    s1={'V':[],'W':[]}
    multi={s:[c for c in itertools.combinations_with_replacement(one[s],2) if not(c[0]==c[1]!='n')] for s in 'VW'}
    def addsolo(s,w,v,other_multi):
        if w=='n': s1[s].append(v); (missN[s].append(v) if other_multi else None)
        else: use[w].append(v);solo[w].append(v)
    def addmulti(s,c,v):
        for w in c:
            if w=='n': slots[s].append(v)
            else: use[w].append(v)
    for a in one['V']:
        for b in one['W']: v=N(f's{a}{b}');sg.append(v);addsolo('V',a,v,False);addsolo('W',b,v,False)
        for c in multi['W']: v=N(f's{a}m{c}');sg.append(v);addsolo('V',a,v,True);addmulti('W',c,v)
    for b in one['W']:
        for c in multi['V']: v=N(f's m{c}{b}');sg.append(v);addsolo('W',b,v,True);addmulti('V',c,v)
    # high vertices of B, leaves
    lf=[];eH={}
    adj={(x,y):M.NewBoolVar(f'a{x}{y}') for x,y in itertools.combinations(HB,2)}
    hsolo={'V':[],'W':[]}
    for x in HB:
        n={}
        for s in 'VW':
            k=N(f'n{x}{s}',6);M.Add(k>=1);iss=M.NewBoolVar('');M.Add(k==1).OnlyEnforceIf(iss);M.Add(k>=2).OnlyEnforceIf(iss.Not());n[s]=k
            pr={w:M.NewBoolVar(f'{x}~{w}') for w in HV[s]};kn=N('',6);M.Add(kn+sum(pr.values())==k)
            sn=M.NewBoolVar('');M.AddBoolAnd([iss]).OnlyEnforceIf(sn);M.Add(kn==1).OnlyEnforceIf(sn);sl=N('',6);M.Add(sl==kn).OnlyEnforceIf(sn.Not());M.Add(sl==0).OnlyEnforceIf(sn)
            M.AddBoolOr([sn,iss.Not()]+[pr[w] for w in pr])
            t=M.NewBoolVar('');M.Add(kn>=1).OnlyEnforceIf(t);M.Add(kn==0).OnlyEnforceIf(t.Not());M.AddBoolOr([sn,iss.Not(),t.Not()])   # solo with a normal neighbour <=> sn
            s1[s].append(sn);hsolo[s].append(sn);slots[s].append(sl)
            for w in pr:
                use[w].append(pr[w]);z=M.NewBoolVar('');M.AddBoolAnd([iss,pr[w]]).OnlyEnforceIf(z);M.AddBoolOr([z,iss.Not(),pr[w].Not()]);solo[w].append(z)
        L=[]
        for a in one['V']:
            for b in one['W']: v=N(f'l{x}{a}{b}',6);L.append(v);addsolo('V',a,v,False);addsolo('W',b,v,False)
        lf+=L;eH[x]=sum(L)+sum(v for k,v in adj.items() if x in k)
        M.Add(1+n['V']+n['W']+eH[x]<=D[x])
    S=sum(sg);Q=sum(q);LF=sum(lf) if lf else 0
    M.Add(S+2*Q+LF+len(HB)==2*r+1)
    delta=LF+len(HB)-0 if HB else 0       # crude: total number of vertices in components with high vertices
    dd=N('dd',50);M.Add(dd>=0)
    # imbalance of a component with h highs and l leaves is at most (its size)-2 if it has an edge; use: sum over highs of max(1,e-1)
    ub=[]
    for x in HB:
        t=N('',10);b0=M.NewBoolVar('');M.Add(t>=1);M.Add(t>=eH[x]-1);M.Add(t==1).OnlyEnforceIf(b0);M.Add(t==eH[x]-1).OnlyEnforceIf(b0.Not());ub.append(t)
    dl_=sum(ub) if ub else 0
    if good: M.Add(S>=dl_+3)
    else: M.Add(S<=dl_+2)
    # classes
    for s in 'VW':
        top=conf=='star' or (conf=='WV' and s=='V') or (conf=='VW' and s=='W')     # s meets Z ;  conf 'WV': W->V->rho
        chainU=conf!='star' and top
        P=N('P'+s);one1=N('o'+s);nons=N('ns'+s);M.Add(P==sum(share[s]) if share[s] else P==0)
        sol=sum(splitN[s])+sum(s1[s])
        two=N('two'+s) if not good else 0           # normal z solo for two non-adjacent bad y (singles, leaves, highs)
        if not good: M.Add(2*two<=sum(s1[s]))
        M.Add(one1==sol-two)
        # wait: 'two' vertices carry two y's: number of carriers = sol - two
        M.Add(P+one1+nons+len(HV[s])==r)
        # free slots: carrier of one y: 1, or 2 if (chain, upper class) and its y is a single that is multi below ; bad y: up to 3 ; non-solo: 2+mu
        cap_ns=4 if top else 3
        e2=N('e2'+s);e3=N('e3'+s)
        if chainU: M.Add(e2<=sum(missN[s])) if missN[s] else M.Add(e2==0)
        else: M.Add(e2==0)
        if good: M.Add(e3==0)
        else: M.Add(e3<=sum(s1[s]))
        M.Add(sum(slots[s])<=one1+e2+3*e3+cap_ns*nons)
        # high vertices: N <= D-1-1 if solo for a good y (star or lower class), D-1 upper class of a chain, D otherwise
        for x in HV[s]:
            U=sum(use[x]) if use[x] else 0;So=sum(solo[x]) if solo[x] else 0
            M.Add(U<=D[x]-(0 if top else 1))
            if good:
                b0=M.NewBoolVar('');M.Add(So==0).OnlyEnforceIf(b0.Not());M.Add(U<=D[x]-(1 if chainU else 2)).OnlyEnforceIf(b0)
        if extra: M.Add(nons+len(HV[s])>=1)
    return M,r
def best(loc,conf,good):
    M,r=model(loc,conf,good);M.Maximize(r);S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=60
    st=S.Solve(M);return (S.StatusName(st),int(S.Value(r)) if st in (cp_model.OPTIMAL,cp_model.FEASIBLE) else None,int(S.BestObjectiveBound()) if st!=cp_model.INFEASIBLE else None)
if __name__=="__main__":
    out={}
    for g in (True,False):
        for conf in ('star','WV'):
            for t in itertools.product('VWB',repeat=4):
                loc=dict(zip((2,3,4,5),t))
                if t[2]>t[3]: continue
                if conf=='star' and (t.count('V'),t)<(0,): continue
                out[g,conf,''.join(t)]=best(loc,conf,g)
        for conf in ('star','WV'):
            X={k[2]:v for k,v in out.items() if k[0]==g and k[1]==conf};print('good' if g else 'few singles',conf,'max r:',max((v[2] or 0) for v in X.values()),{k:v[1:] for k,v in sorted(X.items(),key=lambda t:-(t[1][2] or 0))[:12]},flush=True)

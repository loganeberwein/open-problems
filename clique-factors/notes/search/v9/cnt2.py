import itertools,ta9
from collections import defaultdict
# per (sorted places, HB) : number of near-equitable structures for each s
SM=24;tab={}
for k in range(5):
    for HB in itertools.combinations((2,3,4,5),k):
        L=[(E,tuple(l.items())) for E,l in ta9.structures(HB)];tab[HB]=[[1 if ta9.status(HB,E,dict(l),s) is not None else 0 for s in range(SM)] for E,l in L]
        iso=set();sw={4:5,5:4}
        for E,l in L:
            if 4 in HB and 5 in HB:
                E2=tuple(sorted(tuple(sorted(sw.get(a,a) for a in e)) for e in E));l2=tuple(sorted((sw.get(a,a),b) for a,b in l));iso.add(min((tuple(sorted(E)),tuple(sorted(l))),(E2,l2)))
        tab[HB,'n']=(len(L),len(iso) if iso else len(L));tab[HB,'L']=L
def per(HB,mode,ss):
    L=tab[HB,'L'];T=tab[HB];n=0;seen=set();sw={4:5,5:4}
    for (E,l),row in zip(L,T):
        if mode=='iso' and 4 in HB and 5 in HB:
            a=(tuple(sorted(E)),tuple(sorted(l)));b=(tuple(sorted(tuple(sorted(sw.get(q,q) for q in e)) for e in E)),tuple(sorted((sw.get(q,q),c) for q,c in l)))
            if b in seen and a!=b: continue
            seen.add(a)
        n+=sum(row[s] for s in ss)
    return n
res={}
for mode in ('all','iso'):
    for sym45 in (True,False):
        for starsym in (True,False):
            for lo in (0,1):
                for hi in range(10,SM):
                    ss=range(lo,hi+1);st=ch=0
                    for t in itertools.product('VWB',repeat=4):
                        if sym45 and t[2]>t[3]: continue
                        HB=tuple(x for x,q in zip((2,3,4,5),t) if q=='B')
                        if (mode,HB,lo,hi) not in res: res[mode,HB,lo,hi]=per(HB,mode,ss)
                        c=res[mode,HB,lo,hi];ch+=c
                        first=next((q for q in t if q!='B'),'V')
                        if not starsym or first=='V': st+=c
                    res['T',mode,sym45,starsym,lo,hi]=(st,ch)
T=[(k,v) for k,v in res.items() if k[0]=='T']
print('totals equal 46330:',[(k,v) for k,v in T if sum(v)==46330 or v[0]==46330 or v[1]==46330])
M=defaultdict(list)
for k,v in T: M[v[0]].append(('star',k));
for k,v in T:
    for q in M.get(46330-v[1],[]): 
        if q[1][1:4]==k[1:4] : print('mixed range',q[1],k)
for k,v in T:
    if k[4]==0 and 11<=k[5]<=16: print(k[1:],v,sum(v))
print({HB:tab[HB,'n'] for HB in list(tab) if len(HB)<=4 and HB and not isinstance(HB[-1],str) })

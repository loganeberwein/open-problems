# m=4, r=5, equality case: V={x2,x3,x4,v0,w}; pendant edge-pairs at x2,x3,x4; nonsolo B-vertices are connectors joining two members of V.
import itertools,sys
sys.path.insert(0,'.')
from rooted import equi
def matchings(st):  # perfect matchings of a stub list, no pair inside the same vertex
    if not st: yield [];return
    a=st[0]
    for i in range(1,len(st)):
        if st[i]!=a:
            for M in matchings(st[1:i]+st[i+1:]): yield [(a,st[i])]+M
tot=0;bad=0
for wZ in (0,1):
    stubs=['2','2','3','4','v','v','v']+(['w']*3 if wZ else ['w'])
    for M in set(tuple(sorted(m)) for m in matchings(stubs)):
        V=['2','3','4','v','w'];E=[]
        for h in '234': E+= [(h,h+'a'),(h,h+'b'),(h+'a',h+'b')]
        E+=[e for i,(a,b) in enumerate(M) for e in ((a,'c%d'%i),(b,'c%d'%i))]
        if not wZ: E.append(('w','ws'))
        X=sorted(set(V)|{x for e in E for x in e});assert len(X)==16,len(X)
        adj={x:set() for x in X}
        for a,b in E: adj[a].add(b);adj[b].add(a)
        ok=any(equi(frozenset(X)-{z},adj,5) is not None for z in (['v','w'] if wZ else ['v']))
        tot+=1;bad+=not ok
        if not ok: print(wZ,M)
print(tot,"graphs, not colourable:",bad)

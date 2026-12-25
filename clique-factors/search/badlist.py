# enumerate configurations of high vertices inside B (m=4,q=2): B bipartite with parts sizes (r+1,r); normals have e<=1, x2 e<=3, x3,x4 e<=2.
# list normal vertices y for which B-y has no equitable (r,r) 2-colouring.
import itertools
capAll={2:3,3:2,4:2}
best={}
for hs in [h for k in range(0,4) for h in itertools.combinations((2,3,4),k)]:
    worst=(0,None)
    for side in itertools.product((0,1),repeat=len(hs)):
        sd=dict(zip(hs,side));pairs=[(a,b) for a,b in itertools.combinations(hs,2) if sd[a]!=sd[b]]
        for k in range(len(pairs)+1):
            for E in itertools.combinations(pairs,k):
                deg={h:sum(h in e for e in E) for h in hs}
                if any(deg[h]>capAll[h] for h in hs): continue
                for lv in itertools.product(*[range(capAll[h]-deg[h]+1) for h in hs]):
                    L=dict(zip(hs,lv))
                    # components
                    comp={h:h for h in hs}
                    for _ in hs:
                        for a,b in E: comp[a]=comp[b]=min(comp[a],comp[b])
                    def imb(L):
                        d={}
                        for h in hs:
                            s=1 if sd[h]==0 else -1
                            d[comp[h]]=d.get(comp[h],0)+s-s*L[h]
                        return d
                    tot=sum(imb(L).values())
                    for iso0 in range(0,8):
                        iso2=tot+iso0-1
                        if iso2<0: continue
                        def ok(d,I):  # I free isolated vertices
                            return any(abs(sum(s*x for s,x in zip(sg,d)))<=I for sg in itertools.product((1,-1),repeat=len(d)))
                        bad=0;D=list(imb(L).values())
                        if iso0 and not ok(D,iso0+iso2-1): bad+=iso0
                        if iso2 and not ok(D,iso0+iso2-1): bad+=iso2
                        if not ok(D,iso0+iso2+1): print("edge vertex bad!",hs)
                        for h in hs:
                            if L[h]:
                                M=dict(L);M[h]-=1
                                if not ok(list(imb(M).values()),iso0+iso2): bad+=L[h]
                        if bad>worst[0]: worst=(bad,(sd,E,L,iso0,iso2))
    print(hs,worst)

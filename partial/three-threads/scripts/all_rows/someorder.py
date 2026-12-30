"""for the shapes where neither monotone order works: does another order of the corners work?"""
from order import *
fail=[(5,4,3,2),(4,4,3,2,1),(6,5,4,3),(4,4,4,3,2,1),(6,5,3,3,2),(5,5,4,2,2,1),(11,9,8,8,7,6),(10,9,8,7,6,4),(7,6,5,4,3,2),(7,6,5,4,3),(11,10,8,7,7,5),(10,9,8,7,6),(9,7,7,5,5,4),(10,9,8,5,5,4)]
for l in fail:
    cs=corners(l);X={};ok=None;tot=0;num=0
    def G(c,S):
        if (c,S) not in X:X[c,S]=roots(GG(l,(c,),S))
        return X[c,S]
    for p in itertools.permutations(cs):
        L=[G(c,tuple(sorted(p[:i]))) for i,c in enumerate(p)];tot+=1
        if all(x is not None for x in L) and all(comp(a,b) for a,b in itertools.combinations(L,2)):num+=1;ok=ok or p
    print(l,'corner rows',cs,'good orders',num,'of',tot,'e.g.',ok,flush=True)

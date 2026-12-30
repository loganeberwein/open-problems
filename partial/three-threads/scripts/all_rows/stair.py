"""which corner orders give pairwise compatible X_i ; all shapes with exactly 4 corners, |l|<=N"""
import sys
from order import *
from hp import rr
from multiprocessing import Pool
def good(l):
    cs=corners(l);X={};r=len(cs)
    for c in range(r):
        o=[x for x in range(r) if x!=c]
        for j in range(r):
            for S in itertools.combinations(o,j):X[c,S]=rr(GG(l,(cs[c],),tuple(cs[x] for x in S)))
    memo={};g=[]
    for p in itertools.permutations(range(r)):
        L=[(c,tuple(sorted(p[:i]))) for i,c in enumerate(p)];ok=True
        for u,v in itertools.combinations(L,2):
            if (u,v) not in memo:memo[u,v]=X[u] is not None and X[v] is not None and comp(X[u],X[v])
            if not memo[u,v]:ok=False;break
        if ok:g.append(p)
    return g
if __name__=="__main__":
    for l in [(5,4,3,2),(6,5,4,3),(4,3,2,1),(7,6,5,4),(8,7,6,5),(9,8,7,6),(5,5,4,3,2),(8,6,4,2),(9,7,5,3),(6,5,3,3,2),(5,5,4,2,2,1)]:
        g=good(l);print(l,'corners 1..4 = top..bottom; good:',len(g),[''.join(str(x+1) for x in p) for p in g],flush=True)

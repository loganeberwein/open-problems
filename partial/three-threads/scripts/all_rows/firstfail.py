from rules import *
def j(l):
    cs=corners(l);r=len(cs);h=[l[c]+c for c in cs];memo={}
    def Xz(c,S):
        if (c,S) not in memo:memo[c,S]=rr(GG(l,(cs[c],),tuple(cs[x] for x in S)))
        return memo[c,S]
    for p in itertools.permutations(range(r)):
        if all(h[p[i]]>=h[p[i+1]] for i in range(r-1)):
            L=[Xz(c,tuple(sorted(p[:i]))) for i,c in enumerate(p)]
            if all(comp(a,b) for a,b in itertools.combinations(L,2)):return l,True
    return l,False
if __name__=="__main__":
    for l in ((10,8,5,4,4),(11,9,6,5,5)):print(l,'heights',[l[c]+c+1-0 for c in corners(l)],'good orders',[''.join(str(x+1) for x in p) for p in good(l)])
    for q,lo,hi in ((3,25,30),(4,24,28)):
        for n in range(lo,hi+1):
            J=[l for k in range(q,n) for l in parts(n,k) if len(corners(l))==q]
            with Pool(2) as p:o=p.map(j,J,16)
            print(q,'corners n=',n,len(J),'height rule fails:',[l for l,x in o if not x][:12],flush=True)

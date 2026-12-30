"""3-corner shapes: which corner orders make X_1,X_2,X_3 pairwise compatible; and which simple rule picks one"""
from order import *
R=collections.Counter();N=int(sys.argv[1]);bad={}
for n in range(6,N+1):
    for k in range(3,n+1):
        for l in parts(n,k):
            cs=corners(l)
            if len(cs)!=3:continue
            X={}
            for c in cs:
                o=[x for x in cs if x!=c]
                for j in range(3):
                    for S in itertools.combinations(o,j):X[c,S]=roots(GG(l,(c,),S))
            good=set()
            for p in itertools.permutations(range(3)):
                L=[X[cs[c],tuple(sorted(cs[x] for x in p[:i]))] for i,c in enumerate(p)]
                if all(comp(a,b) for a,b in itertools.combinations(L,2)):good.add(p)
            R['total']+=1;R['some']+=bool(good)
            con=[l[c]-1-c for c in cs]                 # contents of corners
            rk=[l[c]+c for c in cs]                     # antidiagonal height
            f=[int(sum(Np(rem(l,c)))) for c in cs]      # number of SYT without c
            for nm,key in dict(height=rk,syt=f,mheight=[-x for x in rk],msyt=[-x for x in f]).items():
                p=tuple(sorted(range(3),key=lambda i:(key[i],i)));R[nm]+=p in good
            for p in good:R[p]+=1
            R['middle last ok']+=any(p[2]==1 for p in good);R['middle first ok']+=any(p[0]==1 for p in good);R['middle middle ok']+=any(p[1]==1 for p in good)
            if not good and len(bad)<5:bad[l]=1
    print(n,dict(R),list(bad),flush=True)

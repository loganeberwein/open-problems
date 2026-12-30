from refined import *
@lru_cache(None)
def Np(l):
    return sum(F(l).values(),fmpz_poly([0])) if l else one
U=fmpz_poly([-1,1])
def Gs(l,S):
    r=fmpz_poly([0])
    for k in range(len(S)+1):
        for Tt in itertools.combinations(S,k):
            m=list(l)
            for i in Tt:m[i]-=1
            r+=U**k*Np(tuple(x for x in m if x))
    return r
if __name__=="__main__":
    R=collections.Counter()
    for n in range(2,int(sys.argv[1])+1):
        for k in range(1,n+1):
            for l in parts(n,k):
                cs=corners(l);D={}
                for j in range(len(cs)+1):
                    for S in itertools.combinations(cs,j):
                        D[S]=roots(Gs(l,S));R['real',D[S] is not None]+=1
                        if D[S] is None and R['real',False]<6:print('not real',l,S)
                for S in D:
                    for S2 in D:
                        if S!=S2 and set(S)<set(S2) and D[S] is not None and D[S2] is not None:
                            ok=ilseq(D[S],D[S2]);R['incl',len(S2)-len(S),ok]+=1
                            if not ok and R['incl',len(S2)-len(S),False]<4:print('fail',l,S,S2)
                for c in cs:  # corner deletion
                    if n>1:R['corner',ilseq(roots(Np(rem(l,c))),D[()])]+=1
        print(n,dict(R),flush=True)

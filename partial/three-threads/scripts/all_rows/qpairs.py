from pairs import *
R=collections.Counter();ex={}
def dn(l,T):
    m=list(l)
    for i in T:m[i]-=1
    return tuple(x for x in m if x)
def GG(l,T,S): # G_{l-T,S}, S,T disjoint corner sets of l
    r=fmpz_poly([0])
    for j in range(len(S)+1):
        for W in itertools.combinations(S,j):r+=U**j*Np(dn(l,T+W))
    return r
for n in range(3,int(sys.argv[1])+1):
    for k in range(2,n+1):
        for l in parts(n,k):
            cs=corners(l)
            for a,b in itertools.combinations(cs,2):
                o=[c for c in cs if c not in(a,b)]
                for j in range(len(o)+1):
                    for S in itertools.combinations(o,j):
                        q=GG(l,(a,),S)*GG(l,(b,),S)-GG(l,(a,b),S)*GG(l,(),S);full=j==len(o)
                        ty=('full' if full else 'part',len(cs),'coef' if all(c<=0 for c in q.coeffs()) else 'mixed',signs(q));R[ty]+=1
                        if full and not ty[3] and ty not in ex:ex[ty]=(l,a,b,S,str(q))
for r in sorted(R.items()):print(r)
print(ex)

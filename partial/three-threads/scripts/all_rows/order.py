from corner_all import *
from compat import comp
def GG(l,T,S):
    r=fmpz_poly([0])
    for j in range(len(S)+1):
        for W in itertools.combinations(S,j):
            m=list(l)
            for i in T+W:m[i]-=1
            r+=U**j*Np(tuple(x for x in m if x))
    return r
if __name__=="__main__":
    R=collections.Counter();ex={}
    for n in range(4,int(sys.argv[1])+1):
        for k in range(3,n+1):
            for l in parts(n,k):
                cs=corners(l)
                if len(cs)<3:continue
                X={}
                for c in cs:
                    o=[x for x in cs if x!=c]
                    for j in range(len(o)+1):
                        for S in itertools.combinations(o,j):X[c,S]=roots(GG(l,(c,),S))
                good=[]
                for p in itertools.permutations(range(len(cs))):
                    L=[X[cs[c],tuple(sorted(cs[x] for x in p[:i]))] for i,c in enumerate(p)]
                    if all(comp(a,b) for a,b in itertools.combinations(L,2)):good.append(p)
                R[len(cs),'some order',bool(good)]+=1
                for p in itertools.permutations(range(len(cs))):R[len(cs),p if len(cs)==3 else 'x',p in good]+=1
                if not good and len(ex)<4:ex[l]=1;print('no order',l)
                # all pairs X[c,S],X[d,S'] with S,S' any
        print(n,{k:v for k,v in R.items()},flush=True)

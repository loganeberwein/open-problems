"""corner statement on random shapes with 6 to 9 rows: G_{l,S} real-rooted, G_{l,S} << G_{l,S+c} for all S, c ; and N_{l-c} << N_l"""
from base import *
from refined import ilseq,corners
from functools import lru_cache
import sys,time
U=fmpz_poly([-1,1])
def rr(p):
    p=fmpz_poly(p) if not isinstance(p,fmpz_poly) else p
    if p.gcd(p.derivative()).degree()<=0:
        z=[]
        for a,_ in p.complex_roots():
            if not a.imag==0:return None
            z.append(float(a.real.mid()))
        return sorted(z)
    return roots(p)
if __name__=="__main__":
    seed,tl=int(sys.argv[1]),float(sys.argv[2]);R=random.Random(seed);T=time.time();ns=np_=nc=0;bad=[];big=0
    while time.time()-T<tl:
        k=R.choice((6,7,8,9));mxl=R.choice((4,6,9,14));l=tuple(sorted((R.randint(1,mxl) for _ in range(k)),reverse=True));n=sum(l)
        if n>70:continue
        cs=corners(l);NN={}
        def nn(T_):
            if T_ not in NN:
                m=list(l)
                for i in T_:m[i]-=1
                NN[T_]=fmpz_poly(N(tuple(x for x in m if x)))
            return NN[T_]
        D={}
        for j in range(len(cs)+1):
            for S in itertools.combinations(cs,j):
                p=fmpz_poly([0])
                for t in range(j+1):
                    for Tt in itertools.combinations(S,t):p+=U**t*nn(Tt)
                D[S]=rr(p)
                if D[S] is None:bad.append((l,S,'not real'))
        for S in D:
            for c in cs:
                if c not in S and D[S] is not None:
                    S2=tuple(sorted(S+(c,)));np_+=1
                    if D[S2] is None or not ilseq(D[S],D[S2]):bad.append((l,S,c))
        for c in cs:
            nc+=1
            if not ilseq(rr(nn((c,))),D[()]):bad.append((l,'del',c))
        ns+=1;big=max(big,n)
    print('seed',seed,'shapes',ns,'max size',big,'pairs',np_,'deletions',nc,'violations',len(bad),bad[:3])

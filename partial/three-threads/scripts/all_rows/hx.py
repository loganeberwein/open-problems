"""exhaustive: G_{l,S} << G_{l,S+c} for all shapes of size n (up to transposition), all S, c. usage hx.py nmin nmax [del]  (del: only N_{l-c} << N_l)"""
from hp import *
import multiprocessing as mp
def conj(l):return tuple(sum(1 for x in l if x>i) for i in range(l[0]))
def job(l):
    cs=corners(l);NN={};bad=0;c1=c2=0
    def nn(T_):
        if T_ not in NN:
            m=list(l)
            for i in T_:m[i]-=1
            m=tuple(x for x in m if x)
            if len(m)>1 and len(m)>m[0]:m=conj(m)
            NN[T_]=fmpz_poly(N(m)) if m else fmpz_poly([1])
        return NN[T_]
    D={}
    for j in range(len(cs)+1 if not DEL else 1):
        for S in itertools.combinations(cs,j):
            p=fmpz_poly([0])
            for t in range(j+1):
                for Tt in itertools.combinations(S,t):p+=U**t*nn(Tt)
            D[S]=rr(p)
            if D[S] is None:return l,1,0,0
    for S in D:
        for c in cs:
            if c not in S and not DEL:
                c1+=1;bad+=not ilseq(D[S],D[tuple(sorted(S+(c,)))])
    for c in cs:c2+=1;bad+=not ilseq(rr(nn((c,))),D[()])
    return l,bad,c1,c2
DEL='del' in sys.argv
if __name__=="__main__":
    with mp.Pool(2) as P:
        for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
            L=[l for k in range(1,n+1) for l in parts(n,k) if l>=conj(l)];T=time.time();a=b=0;B=[]
            for l,bad,c1,c2 in P.imap_unordered(job,L,chunksize=20):
                a+=c1;b+=c2
                if bad:B.append(l)
            print('n',n,'shapes up to transposition',len(L),'chain pairs',a,'deletions',b,'violations',len(B),B[:3],round(time.time()-T),'s',flush=True)

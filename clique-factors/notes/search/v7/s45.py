from cube import *
import time
bd=(6,5,4,4)
P=[(a,hp) for a in (3,2,1) for hp in places(5,a,4) if hp[2]<=hp[3]]
# symmetric free classes: places() keeps first-use order, with hp[2]<=hp[3] a valid representative may be lost -> canonical form instead
def canon(a,hp):
    best=None
    for h in (hp,(hp[0],hp[1],hp[3],hp[2])):
        ren={};o=[]
        for c in h:
            if c>a:
                if c not in ren: ren[c]=a+1+len(ren)
                c=ren[c]
            o.append(c)
        o=tuple(o)
        if best is None or o<best: best=o
    return best
S=sorted({(a,canon(a,hp)) for a in (3,2,1) for hp in itertools.product(range(4),repeat=4)},key=lambda x:(-x[0],x[1]))
if __name__=="__main__":
    print(len(S),[sum(1 for x in S if x[0]==a) for a in (3,2,1)])
    random.Random(4).shuffle(S)
    def one(j):
        a,hp=j;c=Case(4,5,a,hp,bd);t=time.time();R=c.run(60,images=60);return j,R[0],R[1:4] if R[0]!='COUNTEREXAMPLE' else '',round(time.time()-t)
    with Pool(1) as P:
        for x in P.imap_unordered(one,S[:9]): print(*x,flush=True)

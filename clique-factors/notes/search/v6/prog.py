from cube import *
from collections import Counter
if __name__=="__main__":
    r,m,a,hp,bd=3,6,1,(1,1),(8,7);c=Case(r,m,a,hp,bd);c.bd=bd;print(c.D,c.C)
    todo=[(r,m,a,hp,bd,lab,L,10,100) for lab,L in split(c,(),[],0)];T=time.time()
    with Pool(2) as P:
        n=0;K=Counter()
        for j,R,sub,t in P.imap_unordered(work,todo):
            K[R[0]]+=1
            if sub: print([sum(x) for x in j[5][0]],len(sub),t,R)
    print(K,time.time()-T)

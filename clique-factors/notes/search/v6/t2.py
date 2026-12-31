from cube import *
c=Case(3,6,2,(1,2),(8,7));c.bd=(8,7)
for k in (1,2): print(k,len(cubes(c,k)))
c1=Case(3,6,1,(1,1),(8,7));c1.bd=(8,7);print([len(cubes(c1,k)) for k in (1,2)])
Q=cubes(c,1);random.Random(5).shuffle(Q)
pool=[]
for lab,L in Q[:14]:
    c.cl+=pool;R=c.run(60,images=100,assume=L);pool=c.lazy;print(lab,R[:4] if R[0]!='COUNTEREXAMPLE' else R[0],flush=True)

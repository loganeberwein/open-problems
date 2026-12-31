"""U5 ingredients on genuine counterexamples (raised or unlimited bounds of the high vertices), goodness decided exactly.
 T1 weight of a normal vertex of a terminal class when all y in B are good: <=b if S_z nonempty.
 T2 y normal, good, solo in every accessible class at v normal in V_j: v not in Z, N_B(v)<=b, S_v is contained in the closed neighbourhood of y.
 T3 C a clique of b normal vertices, each solo everywhere, all at the same normal v_j in every V_j : impossible for a<=b+1.
 T4 U3.1: all good, 1<=a<=b : a terminal class contains a high vertex."""
import random,time,sys
from collections import Counter
from near import Near
from best import U,lib
rng=random.Random(int(sys.argv[2]));T=time.time();c=Counter();full=0
while time.time()-T<float(sys.argv[1]):
    m=rng.choice((4,5,5,6,6,7));a=rng.randint(1,m-2);b=m-1-a;r=rng.choice((2,3,4) if m<=5 else (2,3))
    bd=tuple(sorted((None if rng.random()<.4 else 2*m-2-i+rng.randint(0,3) for i in range(2,m+1)),key=lambda q:-(q or 99)))
    hp=tuple(rng.randrange(0,m-1) for _ in range(m-1));N=Near(r,m,a,hp,bd,order=True)
    if not N.ok or N.n+m-2>31: continue
    N.prepare(2);R=N.run(8,seed=rng.randrange(99));c[R[0]]+=1
    if R[0]!='COUNTEREXAMPLE': continue
    Z=set(R[2]);n=N.n;adj=[0]*n
    for x,y in R[3]: adj[x]|=1<<y;adj[y]|=1<<x
    ms=[sum(1<<v for v in k) for k in N.C];H=set(N.H);nb=lambda v,M:bin(adj[v]&M).count('1')
    def reach(avoid):
        A=set();ch=1
        while ch:
            ch=0
            for i in range(m-1):
                if i in A or i==avoid: continue
                if any(v in Z or any(not adj[v]&ms[j] for j in A) for v in N.C[i]): A.add(i);ch=1
        return A
    A=reach(None)
    if 0 in A or len(A)!=a: c['skip']+=1;continue
    # maximal a? random search for better states
    better=False
    for K in N.alternatives(adj,Z,rng,60):
        acc,_=N.better(adj,K,Z,rng)
        if len(acc)>a: better=True;break
    if better: c['not maximal']+=1;continue
    Bm=sum(ms[i] for i in range(m-1) if i not in A);By=[v for v in range(n) if Bm>>v&1]
    good={y:N.equi(adj,Bm&~(1<<y),b,rng) is not None for y in By};allg=all(good.values());c['states a=%d b=%d'%(a,b)]+=1;c['all good']+=allg
    solo=lambda y,j:nb(y,ms[j])==1
    term=[j for j in A if reach(j)==A-{j}]
    if allg:
        for j in term:
            hi=any(v in H for v in N.C[j])
            if 1<=a<=b: c['T4']+=1;c['T4 VIOLATED']+=not hi
            for z in N.C[j]:
                if z in H: continue
                S=[y for y in By if adj[z]>>y&1 and solo(y,j)]
                if S: c['T1']+=1;c['T1 VIOLATED']+=nb(z,Bm)>b
    for y in By:
        if y in H or not good[y] or not all(solo(y,j) for j in A): continue
        for j in A:
            v=(adj[y]&ms[j]).bit_length()-1
            if v in H: continue
            c['T2']+=1;S=[q for q in By if adj[v]>>q&1 and solo(q,j)]
            if v in Z or nb(v,Bm)>b or any(q!=y and not adj[y]>>q&1 for q in S): c['T2 VIOLATED']+=1;print('T2',r,m,a,hp,bd,R[2:],y,v,S)
        C=[y]+[q for q in By if adj[y]>>q&1]
        if len(C)==b and a<=b+1 and all(q not in H and all(solo(q,j) for j in A) for q in C) and all(adj[p]>>q&1 for p in C for q in C if p<q):
            c['cliques']+=1;att=[{(adj[q]&ms[j]).bit_length()-1 for q in C} for j in A]
            if all(len(s)==1 and not s&H for s in att): 
                c['T3 cases']+=1;Kset=set(C)|{next(iter(q)) for q in att};keep=[q for q in range(n) if q not in Kset];ix={q:i for i,q in enumerate(keep)};ad2=[sum(1<<ix[q] for q in keep if adj[p]>>q&1) for p in keep]
                fin=False
                for z0 in Z:
                    if z0 in Kset: continue
                    arr=(U*32)();out=(U*16)()
                    for i in range(len(keep)): arr[i]=ad2[i]
                    if r>1 and lib.equi(arr,len(keep),r-1,((1<<len(keep))-1)&~(1<<ix[z0]),1,out): fin=True
                c['T3: H-K is itself not finishable (Lemma K hypothesis fails)']+=not fin;c['T3 REAL VIOLATION']+=fin
print(sorted(c.items(),key=str))

# exact check of every inequality in the proof of the rank-three Rayleigh inequality for independent sets
import random,itertools
from ray3lib import pts,ind
random.seed(5);n=0;mn=None
for _ in range(20000):
    p=random.choice([2,3,5,7]);V=pts(p);E=random.sample(V,random.randint(3,min(9,len(V))));e,f=E[:2];G=E[2:]
    w={g:random.choice([1,2,3,10,100,1000]) for g in G}
    I=lambda *a:ind(p,*a)
    pr=list(itertools.combinations(G,2));W=lambda q:__import__('math').prod(w[g] for g in q)
    S=sum(w.values());l=sum(w[g] for g in G if not I(e,f,g));R=S-l
    Be=sum(W(q) for q in pr if I(e,*q));Bf=sum(W(q) for q in pr if I(f,*q));P=sum(map(W,pr));T=sum(W(q) for q in itertools.combinations(G,3) if I(*q))
    inR=lambda q:all(I(e,f,g) for g in q)
    N=sum(W(q) for q in pr if inR(q) and I(e,*q) and I(f,*q));TR=sum(W(q) for q in itertools.combinations(G,3) if inR(q) and I(*q))
    assert TR<=N*R and S*S+Be+Bf-S*R-P>=0 and S*(Be+Bf)-P*R-T>=0 and Be*Bf-T*R>=0
    assert (1+S+Be)*(1+S+Bf)-(1+S+P+T)*(1+R)==l+(S*S+Be+Bf-S*R-P)+(S*(Be+Bf)-P*R-T)+(Be*Bf-T*R)
    n+=1
print('exact tests of all steps:',n,'violations: 0')

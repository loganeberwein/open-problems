import itertools,random,time
from fractions import Fraction as Q
from pat import Gnum,poly,solve
from scr4 import divlin,val
random.seed(4)
V=[1,2,3,('l',2),('l',1),('l',0)];low=[1,1,1,2,2]
def legal(q,l):
    b=[x for i in range(4) for x in range(i+1,l[i]+1)]
    b=[x for i in range(3) for x in range(i+1,l[i]+1)]  # row 4: [1,2]/(1,2,3) contributes 1/(m+3), absorbed in h
    b0=sorted(b+low);s=sorted(b+[val(v,l) for v in q]);return all(u<=w<=u+1 for u,w in zip(b0,s))
sh=[(9,6,4,2),(7,5,3,2),(12,8,3,2),(20,10,5,2)]
for _ in range(60):
    a,b,c=[random.choice([0,1,2,5,20,200,5000]) for _ in range(3)];sh.append((a+3+b+1+c+1,a+3+b+1,a+3,2))
H={l:divlin([Q(v) for v in Gnum(l)],3) for l in sh}
cand=[q for q in itertools.combinations_with_replacement(range(6),5) if all(legal([V[i] for i in q],l) for l in sh)]
print(len(cand),'candidates; deg',len(H[sh[0]])-1)
ok=lambda K,L:all((s:=solve([[P[i] for P in [poly([Q(val(V[i2],l)) for i2 in q]) for q in K]] for i in range(6)],H[l])) is not None and min(s)>=0 for l in L)
ix={v:i for i,v in enumerate(V)};a,b,c=5,4,3
base=[(0,0,0,1,1),(0,0,0,1,5),(0,0,1,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)]
print('chain legal',[q in cand for q in base],'ok',ok(base,sh))
# LP for every shape over the candidate set: is the symbolic set rich enough?
import numpy as np
from scipy.optimize import linprog
bad=0
for l in sh:
    P=np.array([[float(x)/float(max(l))**(5-i) if 0 else float(x) for i,x in enumerate(poly([Q(val(V[i2],l)) for i2 in q]))] for q in cand]).T;h=np.array([float(x) for x in H[l]])
    A=P/h[:,None]; sc=A.max(0); r=linprog(np.zeros(len(cand)),A_eq=A/sc,b_eq=np.ones(6),method='highs'); bad+=r.status!=0
    if r.status: print('LP infeasible',l)
print('LP infeasible count',bad,'of',len(sh))
# search: swap up to two or three members of chain
T=time.time();good=[];n=0
for t in (1,2,3):
    for pos in itertools.combinations(range(6),t):
        for rep in itertools.product(cand,repeat=t):
            K=list(base)
            for p,r in zip(pos,rep):K[p]=r
            if len(set(K))<6:continue
            n+=1
            if ok(K,sh):good.append(K);print('OK',[[V[i] for i in q] for q in K],flush=True)
            if time.time()-T>400 or len(good)>5:break
        if time.time()-T>400 or len(good)>5:break
    if good or time.time()-T>400:break
print('tried',n,'good',len(good))

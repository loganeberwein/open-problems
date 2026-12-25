# common 7-term supports for generic four-row shapes: terms = low part (from 1,2,3) times the nested top part L1, L1L2, L1L2L3, L1L2L3L4
import itertools,random,numpy as np,time
from fractions import Fraction as Q
from pat import Gnum,poly,solve
def legal(q,l,low=[1,1,1,2,2,3]):
    b=[x for i in range(4) for x in range(i+1,l[i]+1)];b0=sorted(b+low);s=sorted(b+list(q))
    return all(u<=w<=u+1 for u,w in zip(b0,s))
random.seed(7)
sh=[(20,14,8,3),(40,30,20,10),(200,100,50,25),(2000,300,50,3),(9,8,7,3),(20,14,9,4),(60,45,30,15),(400,300,200,100),(2000,400,80,16)]
top=lambda k,l:[x+1 for x in l[:k]]
pool=[]
for k in range(5):
    for lo in itertools.combinations_with_replacement((1,2,3),6-k):
        if all(legal(list(lo)+top(k,l),l) for l in sh):pool.append((k,lo))
print(len(pool),pool)
def row(l):
    h=[Q(v) for v in Gnum(l)];A=np.array([[float(x/t) for x,t in zip(poly([Q(v) for v in list(lo)+top(k,l)]),h)] for k,lo in pool]).T
    return A/A.max(0)
As=[row(l) for l in sh];T=time.time();surv=[]
it=itertools.combinations(range(len(pool)),7)
tot=0
while time.time()-T<420:
    K=np.array(list(itertools.islice(it,100000)))
    if len(K)==0:print('exhausted');break
    tot+=len(K);kk=np.array([p[0] for p in pool])[K];K=K[(np.sort(kk)[:, :1]==0).ravel()] if 0 else K
    for A in As:
        if len(K)==0:break
        M=A[:,K].transpose(1,0,2);d=np.linalg.svd(M,compute_uv=False)[:,-1] if 0 else np.linalg.det(M)
        g=np.abs(d)>1e-250;K=K[g];M=M[g]
        try:x=np.linalg.solve(M,np.ones((len(K),7,1)))[...,0]
        except np.linalg.LinAlgError:
            x=np.array([np.linalg.lstsq(q,np.ones(7),rcond=None)[0] for q in M])
        r=np.abs(np.einsum('nij,nj->ni',M,x)-1).max(1)
        K=K[(x.min(1)>-1e-6*np.abs(x).max(1))&(r<1e-3)]
    surv+=[tuple(k) for k in K]
print('subsets',tot,'float survivors',len(surv))
good=[]
for K in surv:
    ok=True
    for l in sh:
        P=[poly([Q(v) for v in list(pool[i][1])+top(pool[i][0],l)]) for i in K];s=solve([[p[i] for p in P] for i in range(7)],[Q(v) for v in Gnum(l)])
        if s is None or min(s)<0:ok=False;break
    if ok:good.append(K)
print('exact survivors',len(good))
for K in good[:12]:print([(''.join(map(str,pool[i][1])),pool[i][0]) for i in K])
import pickle;pickle.dump([[pool[i] for i in K] for K in good],open('good4g.pkl','wb'))

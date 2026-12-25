import pickle,random,numpy as np,itertools,time
from fractions import Fraction as Q
from pat import Gnum,poly
good=pickle.load(open('good4g.pkl','rb'));random.seed(1)
top=lambda k,l:[x+1 for x in l[:k]]
terms=sorted({t for K in good for t in K});ix={t:i for i,t in enumerate(terms)};G=np.array([[ix[t] for t in K] for K in good])
sh=[l for l in itertools.product(range(14,2,-1),repeat=4) if l[0]>=l[1]>=l[2]>=l[3] and l[0]>l[3]]
big=[]
for _ in range(500):
    d=[random.choice([0,1,2,3,5,10,30,100,1000]) for _ in range(3)];c=random.choice([3,4,6,10,30,100,1000]);l=(c+sum(d),c+d[0]+d[1],c+d[0],c)
    if sum(d):big.append(l)
def cov(l):
    h=[Q(v) for v in Gnum(l)];A=np.array([[float(x/t) for x,t in zip(poly([Q(v) for v in list(lo)+top(k,l)]),h)] for k,lo in terms]).T;A=A/A.max(0)
    M=A[:,G].transpose(1,0,2);out=np.zeros(len(G),bool)
    s=np.linalg.svd(M,compute_uv=False);g=s[:,-1]>1e-15*s[:,0]
    x=np.linalg.solve(M[g],np.ones((g.sum(),7,1)))[...,0];r=np.abs(np.einsum('nij,nj->ni',M[g],x)-1).max(1)
    out[g]=(x.min(1)>-1e-7*np.abs(x).max(1))&(r<1e-4);return out
S=np.array([cov(l) for l in sh]);B=np.array([cov(l) for l in big])
print(len(sh),len(big));tot=S.mean(0)+B.mean(0)
for i in np.argsort(-tot)[:8]:print(round(S[:,i].mean(),3),round(B[:,i].mean(),3),[(''.join(map(str,lo)),k) for k,lo in good[i]])
un=[l for l,r in zip(sh,S) if not r.any()];ub=[l for l,r in zip(big,B) if not r.any()]
print('uncovered small',len(un),un[:60]);print('uncovered big',len(ub),ub[:60])
pickle.dump((sh,S,big,B),open('cov.pkl','wb'))

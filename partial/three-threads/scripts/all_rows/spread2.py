"""s(p)=max over x>0 and pairs of |mu_i(x)-mu_j(x)|, mu_i(x)=x X_i'(x)/X_i(x).  compatible => s<=1.  Tests: is s<=1 sufficient? which score picks a good order?"""
from rules import *
import numpy as np
XS=np.array([10.0**(e/4) for e in range(-24,25)])
def mu(p):
    c=[int(x) for x in p.coeffs()];
    while c and c[0]==0 and False:c.pop(0)
    m=max(c);c=np.array([float(x)/float(m) for x in c]);n=len(c);k=np.arange(n);lp=np.where(c>0,np.log(np.maximum(c,1e-300)),-np.inf)
    out=[]
    for x in XS:
        w=lp+k*np.log(x);w=np.exp(w-w.max());out.append((w*k).sum()/w.sum())
    return np.array(out)
def job(l):
    cs=corners(l);r=len(cs);M={};g=set(good(l));res=[]
    for c in range(r):
        o=[x for x in range(r) if x!=c]
        for j in range(r):
            for S in itertools.combinations(o,j):M[c,S]=mu(GG(l,(cs[c],),tuple(cs[x] for x in S)))
    i1=24
    for p in itertools.permutations(range(r)):
        A=np.array([M[c,tuple(sorted(p[:i]))] for i,c in enumerate(p)]);sp=A.max(0)-A.min(0)
        res.append((float(sp.max()),float(sp[i1]),float(sp.mean()),p in g,p))
    return l,res
if __name__=="__main__":
    for q,N in ((3,int(sys.argv[1])),(4,int(sys.argv[2])),(5,int(sys.argv[3]))):
        J=[l for n in range(6,N+1) for k in range(q,n) for l in parts(n,k) if len(corners(l))==q]
        with Pool(2) as p:O=p.map(job,J,8)
        a=[(x[0],x[3]) for l,o in O for x in o];R=collections.Counter((s<=1+1e-6,g) for s,g in a)
        print(q,'corners',len(O),'(sup spread<=1, good):',dict(R))
        for i,nm in ((0,'sup'),(1,'x=1'),(2,'log-average')):
            bad=[l for l,o in O if not min(o,key=lambda x:(round(x[i],9),))[3]];print('   order of least',nm,'spread good:',len(O)-len(bad),'fails',bad[:6])
        fp=[(l,x[4],round(x[0],4)) for l,o in O for x in o if x[0]<=1+1e-6 and not x[3]];print('   sup<=1 but not good:',len(fp),fp[:6],flush=True)

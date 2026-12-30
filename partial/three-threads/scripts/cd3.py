# adversarial search: contraction vs deletion for rank-3 matroids on boards whose other rows have one cell each
import numpy as np,itertools,random,sys,time
from math import lgamma,exp
from ray3lib import pts,ind
from multiprocessing import Pool
def polys(p,e,G):
    n=len(G);pr=[(i,j) for i,j in itertools.combinations(range(n),2)]
    u2=[q for q in pr if ind(p,e,G[q[0]],G[q[1]])];t=[q for q in itertools.combinations(range(n),3) if ind(p,*[G[i] for i in q])]
    return np.array(pr),np.array(u2).reshape(-1,2),np.array(t).reshape(-1,3)
def ev(P,x):  # x: (K,n)
    pr,u2,t=P;S=1+x.sum(1);u=S+(x[:,u2[:,0]]*x[:,u2[:,1]]).sum(1) if len(u2) else S
    v=S+(x[:,pr[:,0]]*x[:,pr[:,1]]).sum(1)+((x[:,t[:,0]]*x[:,t[:,1]]*x[:,t[:,2]]).sum(1) if len(t) else 0);return u,v
def series(nc,ac,w,ex):
    lo=max([a for a in ac]+[a for _,a in ex]);cap=[a+n for n,a in zip(nc,ac)];hi=min(cap+[a+n for n,a in ex])
    ks=list(range(lo,hi+1));T=[i for i,c in enumerate(cap) if c==hi]
    ext=len(T)<=2 and all(a+n>hi for n,a in ex)      # one more term: tight columns must be covered by the matroid row
    if ext:ks.append(hi+1)
    if len(ks)<2 or len(ks)>12:return None
    EPS=1e-8;lb=[];rho=[]
    for k in ks:
        L=0;r=[]
        for n,a in list(zip(nc,ac)):
            if k-a<=n:L+=lgamma(n+1)-lgamma(k-a+1)-lgamma(n-k+a+1);r.append((k-a)/(n-k+a+1))
            else:L+=np.log(EPS);r.append(1/EPS)
        for n,a in ex:L+=lgamma(n+1)-lgamma(k-a+1)-lgamma(n-k+a+1)
        lb.append(L);rho.append(r)
    return np.array(ks),np.array(lb),np.array(rho)*w
def gap(P,nc,ac,w,ex):
    r=series(nc,ac,w,ex)
    if r is None:return None
    ks,lb,rho=r;u,v=ev(P,rho);s=np.exp(lb-lb.max())
    # rescale q for conditioning
    cu=u*s;cv=v*s;K=len(ks);t=(cv[0]/cv[-1])**(1/(K-1));sc=t**np.arange(K);cu=cu*sc;cv=cv*sc
    zu=np.roots(cu[::-1]);zv=np.roots(cv[::-1]);im=max(np.abs(zu.imag/np.abs(zu)).max(),np.abs(zv.imag/np.abs(zv)).max())
    if im>1e-3:return -10-im
    a=np.sort(np.log(-zu.real));b=np.sort(np.log(-zv.real))   # |zeros| ascending. N counts zeros in (x,0]: N_u<=N_v<=N_u+1 : v's i-th smallest <= u's i-th, u's i-th <= v's (i+1)-th
    g=(a-b).min()
    if len(a)>1:g=min(g,(b[1:]-a[:-1]).min())
    return g
def climb(seed):
    rd=random.Random(seed);np.random.seed(seed);best=(9,);T=time.time()
    while time.time()-T<BUD:
        p=rd.choice([2,2,3,3,5,7]);V=pts(p);n=rd.randint(3,min(8,len(V)-1));E=rd.sample(V,n+1);P=polys(p,E[0],E[1:])
        m=rd.choice([1,2,3,4,6]);nc=[rd.randint(1,6)+m for _ in range(n)];ac=[rd.randint(0,3) for _ in range(n)];ex=[(m,rd.randint(1,4))] if rd.random()<.8 else []
        w=np.exp(np.random.normal(0,2,n));g=gap(P,nc,ac,w,ex)
        if g is None:continue
        for it in range(400):
            n2=list(nc);a2=list(ac);x2=list(ex);w2=w.copy();r=rd.random()
            if r<.65:
                k=rd.randrange(n);w2[k]*=np.exp(rd.gauss(0,rd.choice([.1,.5,2])))
                if rd.random()<.3:w2=w2*np.exp(rd.gauss(0,.5))
            elif r<.8:k=rd.randrange(n);n2[k]=max(1,n2[k]+rd.choice([-3,-1,1,3,10]))
            elif r<.95:k=rd.randrange(n);a2[k]=max(0,a2[k]+rd.choice([-1,1,2]))
            else:x2=[(rd.randint(1,8),rd.randint(0,6))]
            h=gap(P,n2,a2,w2,x2)
            if h is not None and h<=g:g,nc,ac,w,ex=h,n2,a2,w2,x2
            if g<-1e-3:break
        if g<best[0]:best=(g,p,E,nc,ac,[float(v) for v in w],ex)
        if g<-1e-3:break
    return best
if __name__=="__main__":
    BUD=float(sys.argv[1])
    with Pool(2) as Po:
        for r in Po.map(climb,[1,2]):print(r)
else:BUD=60

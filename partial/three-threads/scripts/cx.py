# two "active" columns x,y; each row a matroid row with effective two-column weight 1+x+y+rho xy (after scaling); reservoirs p(x), r(y) real-rooted.
# search for nonreal zeros of diag [ prod_rows (1+a x+b y+rho a b xy) p(x) r(y) ]
import numpy as np,random,sys,time
def conv2(A,B):
    R=np.zeros((A.shape[0]+B.shape[0]-1,A.shape[1]+B.shape[1]-1))
    for i in range(B.shape[0]):
        for j in range(B.shape[1]):
            if B[i,j]: R[i:i+A.shape[0],j:j+A.shape[1]]+=B[i,j]*A
    return R
def diag(pr,rows,sx,sy):
    A=np.array([[1.]])
    for z in pr[0]: A=conv2(A,np.array([[1.],[z]]))
    for z in pr[1]: A=conv2(A,np.array([[1.,z]]))
    for a,b,rho in rows: A=conv2(A,np.array([[1,b],[a,rho*a*b]]))
    # coefficient x^{k-sx} y^{k-sy}
    c=[A[k-sx,k-sy] if 0<=k-sx<A.shape[0] and 0<=k-sy<A.shape[1] else 0. for k in range(max(A.shape)+max(sx,sy))]
    return c
def score(c):
    c=np.array(c);nz=np.nonzero(c)[0]
    if len(nz)<3:return 9
    c=c[nz[0]:nz[-1]+1]
    if (c<=0).any(): return 9
    z=np.roots(c[::-1]); 
    im=np.abs(z.imag)/np.abs(z)
    if im.max()>1e-5: return -im.max()
    g=np.sort(np.log(-z.real));return np.diff(g).min()
if __name__=="__main__":
    rho=float(sys.argv[1]);random.seed(int(sys.argv[2]));T=time.time();best=(9,)
    while time.time()-T<float(sys.argv[3]):
        np_,nr,m=random.randint(0,3),random.randint(0,3),random.randint(1,4);sh=random.randint(0,3)
        L=lambda s=2.5:np.exp(random.gauss(0,s))
        X=[[L() for _ in range(np_)],[L() for _ in range(nr)]];R=[(L(),L(),rho) for _ in range(m)]
        f=lambda X,R:score(diag(X,R,sh,0))
        c=f(X,R);tt=1.
        for it in range(500):
            Y=[[z*np.exp(random.gauss(0,tt)) for z in q] for q in X];Q=[(a*np.exp(random.gauss(0,tt)),b*np.exp(random.gauss(0,tt)),rho) for a,b,_ in R]
            d=f(Y,Q)
            if d<=c:X,R,c=Y,Q,d
            else: tt=max(.02,tt*.99)
            if c<0:break
        if c<best[0]:best=(c,X,R,sh)
        if c<-1e-3:break
    print(rho,best)

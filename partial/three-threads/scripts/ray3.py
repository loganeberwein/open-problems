# maximize Z0*Zef/(Ze*Zf) over weights, simple rank-3 matroids = point sets in PG(2,p); parallel elements merge into one weight
import numpy as np,itertools,random,sys
from scipy.optimize import minimize
rng=np.random.default_rng(1);random.seed(1)
def pts(p): return [(1,a,b) for a in range(p) for b in range(p)]+[(0,1,a) for a in range(p)]+[(0,0,1)]
def ind(p,a,b,c): return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p!=0
def run(p,E,tries=3):
    e,f=E[:2];G=E[2:];n=len(G)
    A=np.array([ind(p,e,f,g) for g in G],float)
    M=lambda x:np.array([[g!=h and ind(p,x,g,h) for h in G] for g in G],float)/2
    Be,Bf=M(e),M(f);T=np.array([[[len({i,j,k})==3 and ind(p,G[i],G[j],G[k]) for k in range(n)] for j in range(n)] for i in range(n)],float)/6
    P=(1-np.eye(n))/2
    def F(u):
        w=np.exp(u);S=w.sum();Z2=1+A@w
        aw=T@w;bw=aw@w
        Ze=1+S+w@Be@w;Zf=1+S+w@Bf@w;Z0=1+S+w@P@w+w@bw
        v=np.log(Z0)+np.log(Z2)-np.log(Ze)-np.log(Zf)
        g=(1+2*P@w+3*bw)/Z0+A/Z2-(1+2*Be@w)/Ze-(1+2*Bf@w)/Zf
        return -v,-g*w
    best=-9,None
    for _ in range(tries):
        r=minimize(F,rng.normal(0,2,n)+rng.choice([-2,0,3]),jac=True,method='L-BFGS-B',bounds=[(-12,12)]*n)
        if -r.fun>best[0]:best=-r.fun,r.x
    return best
import time
T0=time.time();top=[];N=0
while time.time()-T0<float(sys.argv[1]):
    p=random.choice([2,3,3,5,7]);V=pts(p);k=random.randint(4,min(len(V),12));E=random.sample(V,k)
    b=run(p,E);N+=1;top.append((b[0],p,E,b[1]))
    top=sorted(top,key=lambda t:-t[0])[:3]
print(N,'matroids; largest log ratio',[(t[0],t[1],t[2],np.round(np.exp(t[3]),3)) for t in top])

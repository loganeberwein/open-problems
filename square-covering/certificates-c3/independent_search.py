# separate code (the LP's evaluator band.cpp, floating point): exact totals for several k, then random search + hill climbing for heavy squares
import json,ctypes,numpy as np,sys
from fractions import Fraction as F
d=json.load(open('measure.json' if len(sys.argv)>1 else 'meas3.json'));W=d['W'];lam=d['lam']+[0]*400;al=d['al']+[W]*400
def world(k):
    n=4*k;L=n-1;C=np.zeros((n,n),int);H=np.zeros((n,n+1),int);V=np.zeros((n+1,n),int);P=16
    m=lambda i:min(i,L-i);p=lambda j:min(j,n-j)
    Hd={(i,j):w for i,j,w in d['H']};Vd={(i,j):w for i,j,w in d['V']}
    hz=lambda i,j:(d['bn'][j] if i%4 in(0,3) else d['bf'][j]) if j<12 else 0
    for i in range(n):
        for j in range(n):
            a,b=m(i),m(j);C[i,j]=d['cell'][a][b] if a<P and b<P else al[min(a,b)]
        for j in range(n+1):
            a,b=m(i),p(j)
            if a<P and b<P: w=Hd.get((a,b),0)
            else:
                w=0
                if a>=P: w+=hz(a,b)                      # horizontal line of the bottom/top side
                if b>=P and b%4==0: w+=lam[a]              # line orthogonal to the left/right side
            H[i,j]=w;V[j,i]=w
    return n,C,H,V
for k in(10,11,13,20):
    n,C,H,V=world(k);t=F(int(C.sum()),16*W)+F(int(H.sum()+V.sum()),4*W)-k*k;print('k',k,'total - k^2 =',t,float(t));assert t==F(*d['E'])
n,C,H,V=world(12);lib=ctypes.CDLL('./band.so');PD=ctypes.POINTER(ctypes.c_double);f=lambda z:z.ctypes.data_as(PD)
A=[C.ravel()/W,H.ravel()/W,V.ravel()/W,np.zeros((n+1)**2)];lib.setup.argtypes=[ctypes.c_int]*2+[PD]*4;lib.setup(n,4,*[f(a) for a in A])
lib.search.argtypes=[ctypes.c_double,ctypes.c_int,ctypes.c_int,PD,ctypes.c_double,ctypes.c_uint,ctypes.c_int,PD];out=np.zeros(80000)
rng=np.random.default_rng(5);best=0
for r in range(12):
    ths=np.concatenate([10**rng.uniform(-4,-1,10),rng.uniform(0,.785,14)]);c=lib.search(6.02,12,len(ths),f(ths),1-1e-3,int(rng.integers(1<<30)),3000,f(out))
    if c and out[0]>best:best=out[0];arg=out[1:4].copy()
print('heaviest square found',best,'at',arg)

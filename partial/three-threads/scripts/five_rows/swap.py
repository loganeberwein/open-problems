"""local search over supports: exchange one term at a time, maximise the number of test shapes with all coefficients >=0"""
import numpy as np
LD=np.longdouble
def mats(X,T,par,nodes,D,val):
    out=[]
    for l in T:
        n=X.n;s=l[0];g=X.res(l);pt=np.geomspace(.7,s*1.5,n+1).astype(LD);v=np.array([val(x,l,par) for x in nodes],LD)
        gv=np.log(sum(LD(g[k])*(pt/s)**k for k in range(n+1)))+n*np.log(LD(s));A=np.exp((D@np.log(v[:,None]+pt[None]))-gv[None]).T
        out.append(A/A.max(0))
    return out
def solve(B,R):
    n=len(B);M=np.concatenate([B,R],1)
    for i in range(n):
        p=i+int(np.argmax(np.abs(M[i:,i])))
        if M[p,i]==0:return None
        if p!=i:M[[i,p]]=M[[p,i]]
        M[i]/=M[i,i]
        f=M[:,i].copy();f[i]=0;M-=f[:,None]*M[i][None]
    return M[:,n:]
def improve(As,S,steps=25,rs=None,eps=-1e-15):
    rs=rs or np.random.default_rng(0);S=list(S);m=len(S);N=As[0].shape[1];seen={tuple(sorted(S))};best=None;cur=None
    for st in range(steps):
        cnt=np.zeros((m,N),np.int16);now=0;fail=False
        for A in As:
            Z=solve(A[:,S],np.concatenate([np.ones((m,1),LD),A],1))
            if Z is None:fail=True;break
            a=Z[:,0].astype(float);U=Z[:,1:].astype(float);now+=a.min()>=eps
            with np.errstate(all='ignore'):
                r=a[:,None]/U                       # new coefficient of entering j when i leaves
                ok=(r>=eps)&np.isfinite(r)
                for k in range(m):
                    q=(a[k]-U[k][None]*r)>=eps*max(1,abs(a[k]));q[k]=True;ok&=q
            cnt+=ok
        if fail:break
        if best is None or now>best[0]:best=(now,list(S))
        if now==len(As):return best
        cnt[:,S]=-1
        o=np.argsort(-(cnt+rs.random(cnt.shape)*.9).ravel())[:40];mv=None
        for z in o:
            i,j=divmod(int(z),N);Y=S.copy();Y[i]=j;t=tuple(sorted(Y))
            if t not in seen:mv=(Y,t);break
        if mv is None:break
        S=mv[0];seen.add(mv[1])
        if cnt.max()<best[0]-2:break
    return best

import ctypes
import os,subprocess
HERE=os.path.dirname(os.path.abspath(__file__))+'/'
if not os.path.exists(HERE+'libswap5.so'):subprocess.run(['gcc','-O3','-march=native','-shared','-fPIC',HERE+'swap.c','-o',HERE+'libswap5.so','-lm'],check=True)
lib=ctypes.CDLL(HERE+'libswap5.so')
def improve(As,S,steps=25,rs=None,eps=0):
    m,N=As[0].shape;B=np.ascontiguousarray(np.stack([A.T for A in As]),dtype=LD);s=np.array(S,np.int32);o=np.zeros(m,np.int32);P=ctypes.POINTER(ctypes.c_int)
    lib.improve.restype=ctypes.c_int
    b=lib.improve(m,N,len(As),B.ctypes.data_as(ctypes.c_void_p),s.ctypes.data_as(P),steps,ctypes.c_ulonglong(int(rs.integers(1,10**9)) if rs is not None else 1),ctypes.c_double(0),o.ctypes.data_as(P))
    return (b,list(o)) if b>=0 else None

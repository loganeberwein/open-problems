"""general cone: (1 - r t) H = (q0+q1t+q2t^2)A + (rho0 - rho1 t) t(1-t)A' - (1-t) sum_i (u_i - v_i t + w_i t^2)K_i ; r,rho,u,v,w>=0 . exact range test, LP in floats"""
from modrel import *
from scipy.optimize import linprog
import numpy as np
from flint import fmpq_mat,fmpq
def sysm(l,c,D=(1,2,1,2)):
    """D=(deg of H coefficient, deg q, deg rho (-1: none), deg sigma/(1-t))"""
    A=rem(l,c);ks=[rem(A,i) for i in corners(A)];w=1-T;H=fmpz_poly(P(l));AA=fmpz_poly(P(A));els=[];nm=[];bd=[]
    for e in range(1,D[0]+1):els.append((-1)**(e+1)*T**e*H);nm.append('r%d'%e);bd.append((0,None))   # moved to right side: H = r t H + ...
    for e in range(D[1]+1):els.append(T**e*AA);nm.append('q%d'%e);bd.append((None,None))
    for e in range(D[2]+1):els.append((-1)**e*T**e*T*w*AA.derivative());nm.append('rho%d'%e);bd.append((0,None))
    for k in ks:
        KK=fmpz_poly(P(k))
        for e in range(D[3]+1):els.append((-1)**(e+1)*T**e*w*KK);nm.append('s%d%s'%(e,k));bd.append((0,None))
    return H,els,nm,bd
def solve(l,c,D,obj=None,show=False):
    H,els,nm,bd=sysm(l,c,D);m=max(len(e.coeffs()) for e in els+[H]);n=len(els)
    f=lambda p:[int(x) for x in p.coeffs()]+[0]*(m-len(p.coeffs()))
    M=fmpq_mat([[fmpq(x) for x in r] for r in zip(*([f(e) for e in els]+[f(H)]))]);R,rk=M.rref()
    if any(R[rk-1,j]!=0 for j in range(n))==False:return 'none',None,None
    Ae=[[float(R[i,j].p)/float(R[i,j].q) for j in range(n)] for i in range(rk)];b=[float(R[i,n].p)/float(R[i,n].q) for i in range(rk)]
    r=linprog(obj or [0]*n,A_eq=Ae,b_eq=b,bounds=bd,method='highs')
    return ('pos' if r.status==0 else 'neg'),n-rk,({k:round(v,6) for k,v in zip(nm,r.x) if abs(v)>1e-9} if r.status==0 else None)
if __name__=="__main__":
    fam={'abb rem1':[((a,b,b),0) for b in range(2,15) for a in range(b+1,43) if a+2*b<=44],
         'abb rem3':[((a,b,b),2) for b in range(2,15) for a in range(b+1,43) if a+2*b<=44],
         'aab rem2':[((a,a,b),1) for a in range(3,23) for b in range(1,a) if 2*a+b<=44],
         'aab rem3':[((a,a,b),2) for a in range(3,23) for b in range(1,a) if 2*a+b<=44]}
    for D in ((0,1,-1,1),(0,1,0,1),(1,1,0,1),(1,2,-1,1),(1,2,0,1),(1,2,1,1),(1,2,1,2),(2,3,1,2)):
        for nme,L in fam.items():
            C=collections.Counter();ex={}
            for l,c in L:
                if len(P(l))<2*sum(D)+6:continue
                s,nul,x=solve(l,c,D);C[s,nul]+=1;ex[s]=(l,x)
            print(D,nme,dict(C),'neg e.g.',ex.get('neg',('-',))[0],'pos e.g.',ex.get('pos'),flush=True)

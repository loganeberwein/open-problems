"""exact feasibility by vertex enumeration over Q"""
from modrel import *
from flint import fmpq_mat,fmpq
def vertices(H,els,nm,free,first=False):
    m=max(len(e.coeffs()) for e in els+[H]);n=len(els)
    f=lambda p:[int(x) for x in p.coeffs()]+[0]*(m-len(p.coeffs()))
    order=[j for j in range(n) if free[j]]+[j for j in range(n) if not free[j]]
    F=sum(free)
    M=fmpq_mat([[fmpq(x) for x in r] for r in zip(*([f(els[j]) for j in order]+[f(H)]))]);R,rk=M.rref()
    piv=[]
    for i in range(rk):piv.append(next(j for j in range(n+1) if R[i,j]!=0))
    if n in piv:return 'none',0,[]
    npv=[j for j in range(n) if j not in piv];nul=len(npv);out=[]
    if any(j<F for j in npv):return 'freedep',nul,[]
    rows=[(i,p) for i,p in enumerate(piv) if p>=F]
    # x_p = R[i,n]-sum R[i,j] x_j, x_j>=0 ; vertices: nul tight constraints
    cons=[([fmpq(int(j==k)) for k in npv],fmpq(0)) for j in npv]+[([-R[i,k] for k in npv],R[i,n]) for i,p in rows]
    names=[nm[order[j]] for j in npv]+[nm[order[p]] for i,p in rows]
    for S in itertools.combinations(range(len(cons)),nul):
        if nul:
            A=fmpq_mat([cons[s][0] for s in S])
            if A.det()==0:continue
            x=A.inv()*fmpq_mat([[-cons[s][1]] for s in S]);x=[x[i,0] for i in range(nul)]
        else:x=[]
        v=[sum((a*b for a,b in zip(c[0],x)),c[1]) for c in cons]
        if all(y>=0 for y in v):
            out.append({k:y for k,y in zip(names,v) if y!=0})
            if first:break
    return ('pos' if out else 'neg'),nul,out
if __name__=="__main__":
    import cone2,sys
    fam={'abb rem1':[((a,b,b),0) for b in range(2,15) for a in range(b+1,43) if a+2*b<=44],
         'abb rem3':[((a,b,b),2) for b in range(2,15) for a in range(b+1,43) if a+2*b<=44],
         'aab rem2':[((a,a,b),1) for a in range(3,23) for b in range(1,a) if 2*a+b<=44],
         'aab rem3':[((a,a,b),2) for a in range(3,23) for b in range(1,a) if 2*a+b<=44]}
    for D in ((0,1,0,1),(1,2,-1,1),(1,2,0,1),(1,2,1,1),(1,2,1,2),(2,3,1,2)):
        for nme,L in fam.items():
            C=collections.Counter();ex={}
            for l,c in L:
                if len(P(l))<2*sum(D)+4:continue
                H,els,nm,bd=cone2.sysm(l,c,D);s,nul,o=vertices(H,els,nm,[b[0] is None for b in bd],True);C[s,nul]+=1;ex[s]=(l,o[:1])
            print(D,nme,dict(C),ex.get('neg'),flush=True)

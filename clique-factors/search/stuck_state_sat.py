import sys,itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def find(k,seed=0,forbid=[],Tdeg=(6,5,4),q=2):
    m=q+2; n=k*m
    S=list(range(k-1)); V=list(range(k-1,2*k-1)); B=list(range(2*k-1,n))
    u=0; w2,w3,v0=V[0],V[1],V[2]
    P=IDPool(); e=lambda a,b:P.id(('e',min(a,b),max(a,b)))
    cl=[]
    for a,b in itertools.combinations(range(n),2): e(a,b)
    ind=lambda X:[cl.append([-e(a,b)]) for a,b in itertools.combinations(X,2)]
    ind(S);ind(V)
    pos=0;sizes=[k+1]+[k]*(q-1)
    for s in sizes: ind(B[pos:pos+s]);pos+=s
    cap={u:Tdeg[0],w2:Tdeg[1],w3:Tdeg[2]}
    for a in range(n):
        c=CardEnc.atmost([e(a,b) for b in range(n) if b!=a],cap.get(a,m-1),vpool=P,encoding=EncType.seqcounter);cl+=c.clauses
    for y in B:
        cl.append([e(y,s) for s in S]);cl.append([e(y,z) for z in V])
    for s in S: cl.append([-e(v0,s)])
    solo={}
    for z in V:
        for y in B:
            t=P.id(('s',z,y));solo[z,y]=t
            cl.append([-t,e(z,y)]);[cl.append([-t,-e(x,y)]) for x in V if x!=z]
            cl.append([t,-e(z,y)]+[e(x,y) for x in V if x!=z])
            cl.append([-t]+[e(z,s) for s in S])
        for y1,y2 in itertools.combinations(B,2): cl.append([-solo[z,y1],-solo[z,y2],e(y1,y2)])
    with Cadical153(bootstrap_with=cl) as sol:
        if not sol.solve(): return None
        M=set(x for x in sol.get_model() if x>0)
        return n,S,V,B,[(a,b) for a,b in itertools.combinations(range(n),2) if e(a,b) in M]
if __name__=="__main__":
    for q in (1,2,3):
      for k in (3,4,5):
        m=q+2
        for name,D in (("t=2",(2*m-2,2*m-3,m-1)),("t=3",(2*m-2,2*m-3,max(m,2*m-4)))):
            r=find(k,Tdeg=D,q=q); print("m",m,"k",k,name,"stuck state exists:",r is not None, flush=True)
    r=find(4);print(r)

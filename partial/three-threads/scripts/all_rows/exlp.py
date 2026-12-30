from lim import *
def exact(g,k,nodes,a,maxit=300,start=None,rule='max'):
    """exact feasibility: dual simplex in rationals from a floating-point basis. returns ('yes',basis,coeffs) | ('no',certificate row) | None"""
    n=len(g)-1;D=cands(n,k,len(nodes)-2,a);N=len(D)
    if N<n+1:return None
    P=[pol(nodes,c) for c in D];f=lambda x:fmpq(x.numerator,x.denominator)
    A=fmpq_mat(n+1,N+1,[f(P[j][i]) if j<N else f(g[i]) for i in range(n+1) for j in range(N+1)])
    S=start;Zs=None
    if S is None:
        pt=np.geomspace(.03,30,n+1);gv=np.log(sum(float(c)*pt**i for i,c in enumerate(g)));v=np.array([float(z) for z in nodes]);M=np.exp(D@np.log(v[:,None]+pt[None])-gv[None]).T;M=M/M.max(0)
        q,R=np.linalg.qr(M.T);h=np.linalg.solve(R.T,np.ones(n+1));r=linprog(np.random.default_rng(1).random(N),A_eq=q.T*30,b_eq=h*30,method='highs-ds',options=dict(time_limit=10))
        if r.x is None:
            from scipy.optimize import nnls
            x,_=nnls(q.T,h,maxiter=2000)
        else:x=r.x
        order=np.argsort(-x)
    else:order=np.array(list(S)+[j for j in range(N) if j not in set(S)])
    # exact independent columns in this order
    B=fmpq_mat(n+1,N,[A[i,int(j)] for i in range(n+1) for j in order]);R,rk=B.rref();S=[];
    if rk<n+1:return None
    i=0
    for j in range(N):
        if i<=n and R[i,j]!=0:S.append(int(order[j]));i+=1
    for it in range(maxit):
        BI=fmpq_mat(n+1,n+1,[A[i,s] for i in range(n+1) for s in S]).inv();b=BI*fmpq_mat(n+1,1,[A[i,N] for i in range(n+1)])
        neg=[i for i in range(n+1) if b[i,0]<0]
        if not neg:return 'yes',[tuple(int(x) for x in D[s]) for s in S],[b[i,0] for i in range(n+1)],it
        i=neg[0] if it>60 else max(neg,key=lambda i:-float(b[i,0]))
        row=fmpq_mat(1,n+1,[BI[i,j] for j in range(n+1)])*A
        c=[j for j in range(N) if row[0,j]<0]
        if not c:return 'no',[BI[i,j] for j in range(n+1)],it
        j=c[0] if it>60 else min(c,key=lambda j:float(row[0,j]))
        S[i]=j
    return None
if __name__=="__main__":
    k=int(sys.argv[1]);J=int(sys.argv[2]);tl=float(sys.argv[3]);random.seed(4);n=k*(k-1)//2
    pats=[(1,)*(k-1),(3,)*(k-1),tuple(range(1,k)),tuple(range(k-1,0,-1))]+[tuple(random.choice((1,1,2,3,5,12)) for _ in range(k-1)) for _ in range(6)]
    for gp in pats:
        d=[sum(gp[i:]) for i in range(k-1)]+[0];g=glim(d);T=time.time();hit=None;C={'yes':0,'no':0,None:0};o0=(k-1)/sum(gp);rd=random.Random(1)
        while time.time()-T<tl and not hit:
            sc=rd.choice((.6,.75,.9,1,1.1,1.3,1.6));ra=rd.choice((1.3,1.6,2,2.6,3.5));od=[o0*sc*ra**(j-(J-1)/2) for j in range(J)];nodes=[Q(0)]+[Q(round(100*o/(1+o)),100) for o in od]+[Q(1)]
            if len(set(nodes))<J+2:continue
            a=[0]+[max(0,round(n*(j/J)-k/2+rd.choice((-1,0,0,1)))) for j in range(1,J)]+[n-k]
            r=exact(g,k,nodes,a);C[r and r[0]]+=1
            if r and r[0]=='yes':hit=([str(x) for x in nodes[1:-1]],a,'pivots',r[3])
        print(k,J,gp,hit,C,round(time.time()-T,1),flush=True)

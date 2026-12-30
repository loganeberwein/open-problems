import itertools,numpy as np,pickle,sympy as sp,time,random
b=pickle.load(open('blim.pkl','rb'));d=sp.symbols('d1:5');fb=sp.lambdify(d,b)
random.seed(1);gs=list(itertools.product([1,2,3,6,20],repeat=3))+[tuple(random.choice([1,1,2,4,9,30,100]) for _ in range(3)) for _ in range(60)]
T=[(i,j) for i in range(5) for j in range(5) if i+j<=6]
pf={'D/3':lambda g:sum(g)/3,'D/4':lambda g:sum(g)/4,'D/2':lambda g:sum(g)/2,'D/5':lambda g:sum(g)/5,'(g1+g2)/2':lambda g:(g[0]+g[1])/2,'(g1+2g2+g3)/4':lambda g:(g[0]+2*g[1]+g[2])/4,'(3g1+4g2+3g3)/10':lambda g:(.3*g[0]+.4*g[1]+.3*g[2])}
K=np.array(list(itertools.combinations(range(len(T)),7)));print(len(K))
for nm,f in pf.items():
    alive=K
    cnt=np.zeros(len(K),int)
    for g in gs:
        dv=(sum(g),g[1]+g[2],g[2],0);q=1/f(g);B=np.array([float(v) for v in fb(*dv)])
        cols=[]
        for i,j in T:
            k=6-i-j;pl=np.zeros(7);r=np.poly([-q]*k)[::-1] if k else np.array([1.]);pl[i:i+len(r)]=r;cols.append(pl)
        S=np.array([q**a for a in range(7)]);A=np.array(cols).T*S[:,None];r=(B*S);A/=A.max(0);r/=r.max()
        M=A[:,K].transpose(1,0,2);dt=np.linalg.det(M);ok=np.abs(dt)>1e-13
        x=np.full((len(K),7),-1.);x[ok]=np.linalg.solve(M[ok],np.broadcast_to(r[:,None],(ok.sum(),7,1)))[...,0]
        cnt+=(x.min(1)>-1e-8)
    o=np.argsort(-cnt)[:4];print(nm,len(gs),[(int(cnt[i]),[T[t] for t in K[i]]) for i in o],flush=True)

from lpK import *
def fit(pts,ys):
    c=ys[:];n=len(ys)
    for q in range(1,n):
        for i in range(n-1,q-1,-1):c[i]=(c[i]-c[i-1])/(pts[i]-pts[i-q])
    p=[Q(0)]
    for i in range(n-1,-1,-1):p=padd(pm(p,[-pts[i],Q(1)]),[c[i]])
    while len(p)>1 and p[-1]==0:p.pop()
    return p
def data(a,b,K,ts):
    l=(a,)*K+(b,);ref=tuple(x-2 for x in l);A=list(l);A[K-1]-=1
    ups=[x for u,v in zip(l,ref) for x in range(v+1,u+1)]+F(a,K);out=[]
    for t in ts:
        q=[red(fac(ups+e),ref,t) for e in chain(a,K)];E0=red(fac(ups+list(range(K))),ref,t);h=solve(q,red(rel(l,l,ref),ref,t));x=solve(q,red(rel(tuple(A),l,ref),ref,t));e=solve(q,E0)
        out.append(([p/r for p,r in zip(x,h)],[p/r for p,r in zip(e,h)]))
    return out
if __name__=="__main__":
    pts=[-Q(i) for i in range(1,8)]
    for a,b,K in ((8,5,2),(8,5,3),(12,5,3),(9,8,3),(10,6,4),(12,8,5)):
        D=data(a,b,K,pts);print((a,b,K))
        g=[];xs=[]
        for x,e in D:
            # x + g*e has equal last two
            gm=(x[K-1]-x[K])/(e[K]-e[K-1]);g.append(gm);xs.append([u+gm*v for u,v in zip(x,e)])
        print('  gamma*k',[str(c) for c in fit(pts,g)])
        for j in range(K+1):print('  x%d/h%d'%(j,j),[str(c) for c in fit(pts,[v[j] for v in xs])])
        print('  e/h',[[str(c) for c in fit(pts,[d[1][j] for d in D])] for j in range(K+1)])

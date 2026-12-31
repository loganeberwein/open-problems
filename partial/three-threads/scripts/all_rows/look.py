from ratio import *
for K,b,a in ((3,6,10),(4,7,12)):
    for nm in ('abb row1','abb last','aab last'):
        l=(a,)+(b,)*K if nm[:3]=='abb' else (a,)*K+(b,);r={'abb row1':0,'abb last':K,'aab last':K}[nm];c=b if nm[:3]=='abb' else a
        # polynomiality in t: fit degree
        pts=[-Q(i) for i in range(1,9)];V=[]
        for t in pts:
            x,h=coords(l,r,t,chain(c,K),c);V.append([u/v for u,v in zip(x,h)])
        print(l,nm)
        for j in range(K+1):
            ys=[v[j] for v in V];d=ys[:];n=0
            while any(d):d=[y-x for x,y in zip(d,d[1:])];n+=1
            # Newton -> coefficients
            from fractions import Fraction
            cf=ys[:n];xs=pts[:n]
            for q in range(1,n):
                for i in range(n-1,q-1,-1):cf[i]=(cf[i]-cf[i-1])/(xs[i]-xs[i-q])
            p=[Q(0)]
            for i in range(n-1,-1,-1):p=padd(pm(p,[-xs[i],Q(1)]),[cf[i]])
            print('   j',j,[str(x) for x in p])

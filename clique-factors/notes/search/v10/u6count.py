"""U6, final count: r+2 <= sum of ex(z), with only |S_{x_t}| <= N(x_t); maximum over J, over which high vertices of V lie in Z, and over the normal vertices of Z that F1, F2 force"""
import itertools
for m in range(5,14):
    b=m-2;best=(-99,)
    for bits in range(1<<(m-1)):
        J=[i for i in range(2,m+1) if bits>>(i-2)&1];t=min(J) if J else 99
        for zz in itertools.product((0,1),repeat=len(J)):
            Zh=[j for j,q in zip(J,zz) if q];ex=0
            for j,q in zip(J,zz):
                N=((2*b+2-j) if j<m else b+1)+q;S=0 if q else (N if j==t else sum(1 for k in range(t+1,j) if k not in J));ex+=N+S-(2*b-1)   # U1.3: S_{x_j} consists of x_k in B, t<k<j
                if j==m and j>t and not q: ex=ex-(N+S)+min(N+S,2*N)
            need=max(0,2-len(Zh));                                  # F1
            if not need and not any(j>=m-1 for j in Zh): need=1     # F2
            ex+=need*(2-b);best=max(best,(ex-2,J,Zh))
    print(m,'r <=',best[0],best[1:],'claimed m+1 =',m+1)

import math
from lcrows import rows
from sep_make import zeros
def run(ns,ks):
    A={k:rows(k,max(ns)+1) for k in ks}
    for n in ns:
        K=[k for k in ks if k<=n]
        a=[zeros(A[k][n]) for k in K];b=[zeros(A[k][n+1]) for k in K];d=n-3;best=[]
        for i in range(d):
            for lo,hi,side in ((max(z[i] for z in b),min(z[i] for z in a),'L'),(max(z[i] for z in a),min(z[i+1] for z in b),'R')):
                g=math.log(lo/hi); nat=min(math.log(b[j][i]/a[j][i]) if side=='L' else math.log(a[j][i]/b[j][i+1]) for j in range(len(K)))
                best.append((g/nat,i,side,g,nat))
        best.sort(); print(n,[(round(x[0],3),x[1],x[2],round(x[3],4),round(x[4],4)) for x in best[:3]],flush=True)
run([12,24,48,96,127,160],[3,4,5,6,7,8,12,20,160])

"""U1 arithmetic by independent enumeration; U2.1 by size identity; U2.1 (beta=2, no caps on high vertices) by SAT."""
import itertools as it,sys
def u1(m):
    b=m-2;H=range(2,m+1);bad=[]
    for k in range(0,m):
        for J in it.combinations(H,k):
            t=J[0] if J else None;I=[x for x in H if x not in J]
            for q in range(k+1):
                for ZJ in it.combinations(J,q):
                    for zn in range(0,5):                   # number of normal vertices in Z
                        if len(ZJ)+zn<2: continue           # F1
                        if zn==0 and not any(x>=m-1 for x in ZJ): continue     # F2
                        # S sizes: x_t (|J|>=2): b-1 ; x_j: number of assigned k in I, t<k<j, each k assigned once -> bound each separately
                        tot=zn*(2-b)
                        for j in J:
                            N=(2*b+2-j if j<m else b+1)+(j in ZJ)
                            if j in ZJ: S=0
                            elif j==t: S=(b-1 if len(J)>=2 else N)
                            else: S=sum(t<x<j for x in I)
                            tot+=N+S-(2*b-1)
                        r=max(2,len(J)+zn)
                        if tot>=r+2: bad.append((J,ZJ,zn,tot-2))
    return bad
for m in range(4,15): print(m,'cases left by the count (J, Z among high, normal in Z, max r):',u1(m)[:6])
def u2(m):
    """beta<=2: is there any distribution satisfying |M_i|=s+beta-1-h_i, an outlet, 1.4, caps, and (beta=2) a non-outlet neighbour for X_0's high vertices"""
    a=m-2;D={i:max(m,2*m-1-i) for i in range(2,m+1)};res={}
    for loc in it.product(range(a+1),repeat=m-1):
        beta=loc.count(0)
        if beta>3: continue
        ok=True
        for i in range(1,a+1):
            H=[x for x,l in zip(range(2,m+1),loc) if l==i];good=False
            for s in it.product(*[range(0,D[x]-1-(m-3)+1) for x in H]):
                if any(v==2 and D[x]-1-(m-3)<3 for v,x in zip(s,H)) or (beta==0 and 2 in s): continue
                M=sum(s)+beta-1-len(H)
                if M<0 or (M==0 and all(s)): continue           # outlet: in M_i or high with s=0
                if beta and not H and M<2: continue             # a high vertex of X_0 needs a non-outlet neighbour or two neighbours
                good=True;break
            if not good: ok=False;break
        if ok: res[beta]=res.get(beta,0)+1
    return res
for m in range(4,9): print(m,'placements surviving by beta (<=3):',u2(m))

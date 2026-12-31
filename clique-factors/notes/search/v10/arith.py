"""U6: does condition (C) give the bounds of Rooted_{m-1} for G=H-V ?  All m, all J, Z-memberships, n-values (extreme degrees)."""
import itertools
def D(m,i): return max(m,2*m-1-i)
tot=bad=neg=0
for m in range(5,9):
    for bits in range(1<<(m-1)):
        J={i for i in range(2,m+1) if bits>>(i-2)&1};t=min(J) if J else 99;Gh=[i for i in range(2,m+1) if i not in J]
        opts=[]
        for j in Gh:
            miss=sum(1 for i in J if i<j);o=[]
            for inZ in (0,1):
                for n in (0,1,2,3):
                    okC=(n+miss>=2 and (j<m or n>=1)) if inZ else n+miss>=1
                    d=D(m,j)-(0 if inZ else 1)-n;ZG=inZ or n==0 or (j<t and n==1);o.append((okC,d+(0 if ZG else 1)))
            opts.append(o)
        cap=sorted((D(m-1,i) for i in range(2,m)),reverse=True)
        for c in itertools.product(*opts):
            ds=sorted((x[1] for x in c),reverse=True);ok=all(x<=(cap[p] if p<len(cap) else m-2) for p,x in enumerate(ds))
            if all(x[0] for x in c): tot+=1;bad+=not ok
            else: neg+=not ok
print('with (C):',tot,'violations',bad,'| without (C), bounds fail:',neg)
# normal vertices: not in Z: n>=1 -> d+ <= (m-2)-n+1<=m-2 ; n=0 in Z_G -> m-2 ; in Z with n>=1 -> m-1-n<=m-2
"""U4 general a: goodness and insertion inequalities when every high x_k in B has >=a-1 smaller accessible indices"""
t2=b2=0
for m in range(5,12):
    for a in range(1,m-1):
        b=m-1-a
        for bits in range(1<<(m-1)):
            J={i for i in range(2,m+1) if bits>>(i-2)&1};B=[k for k in range(2,m+1) if k not in J];ms=lambda k,S:sum(1 for j in S if j<k)
            if any(ms(k,J)<a-1 for k in B): continue
            V=[k for k in B if ms(k,J)==a-1]              # possible violators (extra=0)
            for i in V:
                # least violator: smaller ones have extra>=1
                degs=sorted(((max(0,(b if k==m else a+2*b-k)-(1 if (k<i and ms(k,J)==a-1) else 0))) for k in B if k!=i),reverse=True)
                capB=[max(b,2*b-1-p) for p in range(1,b+1)]
                ok=all(x<=(capB[p] if p<b else b-1) for p,x in enumerate(degs))
                for l in [None]+[l for l in J if l>i]:
                    J1=(J|{i})-{l};B1=[k for k in range(2,m+1) if k not in J1]
                    ok2=all(ms(k,J1)>=a-1 for k in B1 if k<m) and (m not in B1 or len(J1)>=a)
                    t2+=1;b2+=not(ok and ok2)
print('U4 cases',t2,'violations',b2)

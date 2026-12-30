"""rows 1 and 3, all three-row shapes, without K2"""
from fib3 import cone,quo
from fib2 import *
from multiprocessing import Pool
TS=[-Q(1,10000),-Q(1,1000),-Q(1,200),-Q(1,50),-Q(1,10),-Q(1,3),-Q(1),-Q(3),-Q(10),-Q(50),-Q(1000),-Q(100000)]
def job(x):
    l,r=x
    A=rm(l,r);ref=tuple(max(1,x-2) for x in l);H=poly(l,ref);pA=poly(A,ref)
    def up(p):
        for a,b in zip(A,ref):p=pm(p,fac(range(b+1,a+1)))
        return p
    B=betas(A);els=[H,pm([Q(0),Q(1)],pA),up(B[0]),[-x for x in up(B[3])]];nm=['mA','b0','-b3']
    for i in cor(A):els.append([-x for x in poly(rm(A,i),ref)]);nm.append('-K%d'%(i+1))
    res=[]
    for t in TS:
        q=quo(els,pA,ref,t);c=cone(q[0],q[1:]);res.append([(nm[i],nm[j]) for i,j in c])
    return l,r,[any('-K2' not in p for p in o) for o in res],[bool(o) for o in res]
if __name__=="__main__":
    N=int(sys.argv[1]);J=[((a,b,c),r) for c in range(4,N) for b in range(c,N) for a in range(b,N) if a+b+c<=N and a>c for r in (0,2) if r==2 or a>b]
    R=collections.Counter();bad=collections.defaultdict(list)
    with Pool(2) as p:
        for l,r,o,f in p.imap_unordered(job,J,20):
            R[r+1,'noK2',all(o)]+=1;R[r+1,'full',all(f)]+=1
            if not all(o):bad[r+1].append((l,[i for i,x in enumerate(o) if not x]))
    print(R)
    for k,v in bad.items():v.sort();print(k,len(v),v[:25])

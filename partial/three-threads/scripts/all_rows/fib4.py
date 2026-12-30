from fib2 import *
from multiprocessing import Pool
TS=[-Q(1,1000),-Q(1,50),-Q(1,10),-Q(1,3),-Q(1),-Q(3),-Q(10),-Q(100),-Q(10000)]
def job(a):
    l,k=a
    s1=all(o for _,o in test(l,k,TS,False));s2=s1 or all(o for _,o in test(l,k,TS,True));return l,k,s1,s2
if __name__=="__main__":
    N=int(sys.argv[1]);J=[((a,b,c),k) for c in range(4,N) for b in range(c,N) for a in range(b,N) if a+b+c<=N and a>c for k in cor((a,b,c))]
    R=collections.Counter();bad=collections.defaultdict(list)
    with Pool(2) as p:
        for l,k,s1,s2 in p.imap_unordered(job,J,20):
            a,b,c=l;ty='abb' if b==c else 'aab' if a==b else 'abc';R[ty,k+1,'A',s1]+=1;R[ty,k+1,'A+box',s2]+=1
            if not s2:bad[ty,k+1].append(l)
            if not s1:bad[ty,k+1,'A'].append(l)
    for x in sorted(R.items()):print(x)
    for k,v in sorted(bad.items(),key=str):v.sort(key=lambda l:(sum(l),l));print(k,len(v),v[:14],v[-6:])

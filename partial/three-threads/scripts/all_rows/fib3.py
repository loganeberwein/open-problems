from fib2 import *
TS=[-Q(1,1000),-Q(1,50),-Q(1,10),-Q(1,3),-Q(1),-Q(3),-Q(10),-Q(100),-Q(10000)]
def cone(h,V):
    cr=lambda u,v:u[0]*v[1]-u[1]*v[0];r=[]
    for x,y in itertools.combinations(range(len(V)),2):
        d=cr(V[x],V[y])
        if d!=0 and cr(h,V[y])/d>=0 and cr(V[x],h)/d>=0:r.append((x,y))
    return r
def quo(els,mod,ref,t):
    a=reduce(mod,ref,t);j=max(range(3),key=lambda i:abs(a[i]));out=[]
    for p in els:
        v=reduce(p,ref,t);f=v[j]/a[j];v=[x-f*y for x,y in zip(v,a)];del v[j];out.append(v)
    return out
def atH(l,c,t,extra):
    ref=tuple(max(0,x-2) for x in l);H=poly(l,ref);els=[poly(rm(l,c),ref)]
    # f<<H, sign of f at a zero of H like H'.  t(1-t)H' ~ mH : so H' has sign -(mH)
    V=[[-x for x in pm([Q(0),Q(1)],H)]]+[poly(rm(l,k),ref) for k in cor(l) if k!=c]
    if extra:
        B=betas(l)
        def up(p):
            for a,b in zip(l,ref):p=pm(p,fac(range(b+1,a+1)))
            return p
        V+=[[-x for x in up(B[0])],up(B[3])]
    q=quo(els+V,H,ref,t);return bool(cone(q[0],q[1:]))
if __name__=="__main__":
    N=int(sys.argv[1]);R=collections.Counter();bad=collections.defaultdict(list)
    for n in range(6,N+1):
        for a in range(1,n):
            for b in range(1,a+1):
                c=n-a-b
                if not(3<=c<=b) or a==c:continue
                l=(a,b,c);ty='abb' if b==c else 'aab' if a==b else 'abc'
                for k in cor(l):
                    m=('row%d'%(k+1))
                    s1=all(o for _,o in test(l,k,TS,False));s2=s1 or (rm(l,k)[1]>=2 and all(o for _,o in test(l,k,TS,True)))
                    s3=all(atH(l,k,t,False) for t in TS);s4=s3 or all(atH(l,k,t,True) for t in TS)
                    R[ty,m,'A-scheme',s1]+=1;R[ty,m,'A+box',s2]+=1;R[ty,m,'H-scheme',s3]+=1;R[ty,m,'H+box',s4]+=1;R[ty,m,'any',s2 or s4]+=1
                    if not(s2 or s4):bad[ty,m].append(l)
                    if not s1:bad[ty,m,'A'].append(l)
    for x in sorted(R.items()):print(x)
    for k,v in bad.items():print(k,len(v),v[:12],v[-3:])

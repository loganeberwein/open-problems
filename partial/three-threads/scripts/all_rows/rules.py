from stair import *
import math
def keys(l):
    cs=corners(l);r=len(cs);c0=[l[c]-1-c for c in cs];h=[l[c]-1+c for c in cs];f=[int(sum(Np(rem(l,c)))) for c in cs]
    mean=[];
    for c in cs:
        p=Np(rem(l,c));mean.append(sum(i*int(x) for i,x in enumerate(p))/int(sum(p)))
    deg=[len(Np(rem(l,c)).coeffs()) for c in cs]
    n=sum(l);cen=sum(l[i]*(l[i]-1)/2-i*l[i] for i in range(len(l)))/n
    return dict(content=c0,height=h,syt=f,mean=mean,absc=[abs(x-cen) for x in c0],abs0=[abs(x) for x in c0],arm=[l[c] for c in cs],minrc=[min(l[c],c+1) for c in cs],maxrc=[max(l[c],c+1) for c in cs],prod=[l[c]*(c+1) for c in cs])
def job(l):
    g=set(good(l));k=keys(l);r=len(corners(l));res={}
    for nm,v in k.items():
        for sg in (1,-1):
            for tie in (1,-1):
                p=tuple(sorted(range(r),key=lambda i:(sg*round(v[i],9),tie*i)));res[nm,sg,tie]=p in g
    rev=all(p[::-1] in g for p in g)
    return l,g,res,rev
if __name__=="__main__":
    N=int(sys.argv[1]);J=[l for n in range(10,N+1) for k in range(4,n) for l in parts(n,k) if len(corners(l))==4]
    R=collections.Counter();O=collections.Counter();rev=0;none=[];pats=collections.Counter()
    with Pool(2) as p:
        for l,g,res,rv in p.imap_unordered(job,J,4):
            for a,b in res.items():R[a]+=b
            for q in g:O[''.join(str(x+1) for x in q)]+=1
            rev+=rv;pats[frozenset(''.join(str(x+1) for x in q) for q in g)]+=1
            if not g:none.append(l)
    print('4-corner shapes, size <=',N,':',len(J),'no good order:',none,'good set closed under reversal:',rev)
    print('orders:',O.most_common());print('rules:',R.most_common(12))
    # smallest set of orders hitting all shapes
    al=sorted(O);
    for s in range(1,6):
        h=[S for S in itertools.combinations(al,s) if all(set(S)&p for p in pats)]
        if h:print('hitting sets of size',s,len(h),h[:6]);break

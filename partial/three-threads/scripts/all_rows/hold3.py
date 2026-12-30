from fib3 import *
from collections import Counter
def ms(l,e):  # [1,a]+[1,a]+[1,b] minus {1,1,2} plus e
    c=Counter(range(1,l[0]+1))+Counter(range(1,l[1]+1))+Counter(range(1,l[2]+1));c[1]-=2;c[2]-=1
    return sorted((c+Counter(e)).elements())
def topoly(m,ref): # multiset m (sorted list) relative to C_ref = f([1,r1]+[1,r2]+[1,r3]-{1,1,2})
    c=Counter(m);r=Counter(range(1,ref[0]+1))+Counter(range(1,ref[1]+1))+Counter(range(1,ref[2]+1));r[1]-=2;r[2]-=1
    d=Counter(c);d.subtract(r)
    if any(v<0 for v in d.values()):return None
    return fac(sorted(d.elements()))
def side(l,t,K=4,show=6):
    a,_,b=l;ref=tuple(x-K for x in l);H=poly(l,ref);A=poly((a,a-1,b),ref);B=poly((a,a,b-1),ref)
    p0=ms(l,[a+1,a+1,a+2]);p2=ms(l,[a+1,1,2]);n=len(p2)
    # lower neighbours eps: p0-1<=eps<=p2 ;  upper delta: p0<=delta<=p2+1   (box conditions: contain [1,L], in [1,L+1]; L=a+1 or a)
    def okbox(m,m2):
        L=max(max(m),max(m2))-1;return set(range(1,L+1))<=set(m) and set(range(1,L+1))<=set(m2)
    E=[];
    vals=sorted(set(p2))
    for k in (1,2):
        for S in itertools.combinations([v for v in vals if v>=b-3],k):
            for sh in itertools.product((1,2),repeat=k):
                e=list(p2)
                for v,s in zip(S,sh):e.remove(v);e.append(v-s)
                e.sort()
                if min(e)>=1 and all(x-1<=y<=z for x,y,z in zip(p0,e,p2)) and okbox(e,p0):E.append(('-eps',S,sh,e))
                f=list(p0);
                if any(v not in f for v in S):continue
                for v,s in zip(S,sh):f.remove(v);f.append(v+s)
                f.sort()
                if all(x<=y<=z+1 for x,y,z in zip(p0,f,p2)) and okbox(f,p2):E.append(('delta',S,sh,f))
    V=[A];nm=[]
    for q in E:
        p=topoly(q[3],ref)
        if p is None:continue
        V.append([-x for x in p] if q[0]=='-eps' else p);nm.append(q[:3])
    V+=[B,[-x for x in pm([Q(0),Q(1)],H)],[-x for x in topoly(p2,ref)],topoly(p0,ref)];nm+=['B',"H'",'-p2','p0']
    q=quo(V,H,ref,t);r=cone(q[0],q[1:]);return [(nm[i],nm[j]) for i,j in r],len(nm)
if __name__=="__main__":
    for l in [(10,10,8),(12,12,8),(9,9,8),(16,16,9),(14,14,11)]:
        d=l[0]-l[2];t0=Q(4,l[0]*d*(d-1)) if d>1 else Q(1)
        for f in (Q(1,100),Q(1,10),Q(1,2),Q(9,10)):
            r,n=side(l,-t0*f);print(l,'t/t0',float(f),n,len(r),r[:5])

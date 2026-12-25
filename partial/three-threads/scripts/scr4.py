import itertools,random,time,sys
from fractions import Fraction as Q
from pat import Gnum,poly,solve
random.seed(3)
def divlin(p,a): # p low->high divided by (m+a)
    p=p[::-1];o=[p[0]]
    for c in p[1:]:o.append(c-a*o[-1])
    assert o[-1]==0;return o[:-1][::-1]
def hnum(l,facs):
    g=[Q(v) for v in Gnum(l)]
    for a in facs:g=divlin(g,a)
    return g
def val(s,l): return s if isinstance(s,int) else l[s[1]]+1
V=[1,2,3,('l',2),('l',1),('l',0)]
low=[1,1,1,2]
def legal(q,l):
    b=[x for i in range(3) for x in range(i+1,l[i]+1)];b0=sorted(b+low);s=sorted(b+[val(v,l) for v in q])
    return all(u<=w<=u+1 for u,w in zip(b0,s))
if __name__=="__main__":
    sh=[(9,6,3,1),(5,5,4,1),(6,4,4,1),(12,3,3,1),(7,7,3,1),(4,3,3,1),(4,4,3,1)]
    for _ in range(80):
        a,b,c=[random.choice([0,0,1,2,5,20,200,5000]) for _ in range(3)];l3=a+3
        if b+c>0: sh.append((l3+b+c,l3+b,l3,1))
    H={l:hnum(l,(2,3)) for l in sh}
    cand=[q for q in itertools.combinations_with_replacement(range(6),4) if all(legal([V[i] for i in q],l) for l in sh)]
    print('legal gammas',len(cand),[tuple(V[i] for i in q) for q in cand])
    le=lambda p,q:all(a<=b for a,b in zip(p,q))
    good=[];T=time.time();n=0
    for K in itertools.combinations(cand,5):
        n+=1;ok=True
        for l in sh:
            P=[poly([Q(val(V[i],l)) for i in q]) for q in K];s=solve([[P[j][i] for j in range(5)] for i in range(5)],H[l])
            if s is None or min(s)<0: ok=False;break
        if ok:good.append(K);print('survivor',[tuple(V[i] for i in q) for q in K],flush=True)
        if time.time()-T>480:break
    print('subsets tried',n,'survivors',len(good),round(time.time()-T))

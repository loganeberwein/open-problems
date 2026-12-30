import itertools,numpy as np,sys,collections,time,pickle,random
from fractions import Fraction as Q
from multiprocessing import Pool
from scipy.optimize import linprog
from pat import Gnum,poly
num=pickle.load(open('num4.pkl','rb'))
def sgn(l,i):
    return sum(c*l[0]**k[0]*l[1]**k[1]*l[2]**k[2]*l[3]**k[3] for k,c in num[i])
def missed(l): return any(sgn(l,i)<0 for i in range(1,7)) or (sgn(l,0)<0 and l[0]>l[1])
NM=['1','2','3','4','L4','L3','L2','L1','L1+1','L1+2','L1+3','L4-1']
def pt(l): return dict(zip(NM,[1,2,3,4,l[3]+1,l[2]+1,l[1]+1,l[0]+1,l[0]+2,l[0]+3,l[0]+4,l[3]]))
def fits(l,names=NM[:11],full=True):
    H=max(l[i]+i for i in range(4));h=[Q(v) for v in Gnum(l)];V=pt(l)
    mult=lambda t:sum(i+1<=t<=l[i] for i in range(4));out=set()
    for L in range(l[0],H+1):
        nm=[n for n in names if V[n]<=L+1];vals={}
        for n in nm:vals.setdefault(V[n],[]).append(n)
        forced=list(range(l[0]+1,L+1));k=6-len(forced);pts=sorted(vals)
        cand=[tuple(sorted(list(q)+forced)) for q in itertools.combinations_with_replacement(pts,k)]
        E=np.array(cand);T=sorted(set(x+d for x in pts+forced for d in(-1,0,1) if 0<=x+d<=L+1))
        cnt=np.array([(E<=t).sum(1) for t in T]).T;cm=np.array([(E<=t-1).sum(1) for t in T]).T;mt=np.array([mult(t) for t in T])
        P=np.array([[float(x/y) for x,y in zip(poly([Q(v) for v in q]),h)] for q in cand]).T;P=P/P.max(0)
        for b in range(len(cand)):
            ok=((cnt<=cnt[b])&(cnt>=cm[b]-mt)).all(1);A=P[:,ok]
            if A.shape[1]<3:continue
            r=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=np.ones(7),method='highs')
            if r.status==0:
                opts=[vals.get(v,[f'={v}']) for v in cand[b]]
                for o in itertools.product(*opts):out.add((L-l[0],tuple(sorted(o,key=lambda s:NM.index(s) if s in NM else 99))))
    return l,H-l[0],out
if __name__=="__main__":
    fam={'scaled':[(100,90,80,70),(100,100,80,60),(100,100,100,40),(100,100,60,60),(100,70,70,70),(100,95,65,40),(100,100,100,99-30),(1000,900,850,700),(1000,1000,800,600)],
         'near':[(103,102,101,100),(100,100,100,99),(101,100,100,100),(105,103,102,100),(110,105,102,100),(101,101,100,100),(1003,1002,1001,1000),(1010,1006,1003,1000),(102,102,102,100),(1030,1020,1010,1000)]}
    with Pool(2) as p:
      for k,v in fam.items():
        c=collections.Counter()
        for l,H,o in p.imap(fits,v):
            print(k,l,'H-l1',H,'missed',missed(l),'bases',len(o),collections.Counter(x[0] for x in o),list(sorted(o))[:2],flush=True);c.update(o)
        print(k,c.most_common(8),flush=True)

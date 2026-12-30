import itertools,numpy as np,sys,random,pickle,time
from fractions import Fraction as Q
from multiprocessing import Pool
from pat import Gnum,poly
from mid import boxok
ST=int(sys.argv[1]) if len(sys.argv)>1 else 0
lows={4:[(1,1,2,3)],3:[(1,1,2),(1,1,3),(1,2,3)] ,2:[(1,1),(1,2),(1,3)],1:[(1,),(2,)],0:[()]}
if ST==0:lows={4:[(1,1,2,3)],3:[(1,1,2)],2:[(1,1)],1:[(1,)],0:[()]}
if ST==2:lows={4:[(1,1,2,3)],3:[(1,2,3)],2:[(1,2)],1:[(1,)],0:[()]}
if ST==3:lows={4:[(1,1,2,3)],3:[(1,1,3)],2:[(1,1)],1:[(1,)],0:[()]}
if ST==4:lows={4:[(1,1,2,3)],3:[(1,2,3)],2:[(2,3)],1:[(3,)],0:[()]}
if ST==5:lows={4:[(1,1,2,3)],3:[(1,1,2)],2:[(1,2)],1:[(2,)],0:[()]}
T=[(lo,j) for i in range(4,-1,-1) for lo in lows[i] for j in range(5) if i+j<=6]
K=np.array(list(itertools.combinations(range(len(T)),7)))
def ext(t,l,p):
    lo,j=t;return list(lo)+[p]*(6-len(lo)-j)+sorted(x+1 for x in l[:j])
PF={'l4*4/(D+4)':lambda l,D:Q(4*l[3],D+4),'1+l4*4/(D+4)':lambda l,D:1+Q(4*l[3],D+4),'1+l4*3/(D+3)':lambda l,D:1+Q(3*l[3],D+3),'2+l4*4/(D+4)':lambda l,D:2+Q(4*l[3],D+4),'2+l4*3/(D+3)':lambda l,D:2+Q(3*l[3],D+3),'1+l4*2/(D+2)':lambda l,D:1+Q(2*l[3],D+2)}
random.seed(3)
sh=[l for l in itertools.product(range(12,2,-1),repeat=4) if l[0]>=l[1]>=l[2]>=l[3] and l[0]>l[3]];sh=random.sample(sh,150)
for _ in range(110):
    d=[random.choice([0,1,1,2,3,5,10,30,100]) for _ in range(3)];c=random.choice([3,4,6,10,30,100,300]);l=(c+sum(d),c+d[0]+d[1],c+d[0],c)
    if sum(d):sh.append(l)
def run(nm):
    f=PF[nm];cnt=np.zeros(len(K),int);ill=0;fails=[]
    R=np.zeros((len(sh),len(K)),bool)
    for s,l in enumerate(sh):
        p=f(l,l[0]-l[3])
        if p<1:continue
        good=np.array([boxok(l,(1,1,2,3,p,p),ext(t,l,p)) for t in T])
        h=[Q(v) for v in Gnum(l)];sc=Q(max(1,int(p)))
        A=np.array([[float(x/y) for x,y in zip(poly([Q(v) for v in ext(t,l,p)]),h)] for t in T]).T;A/=A.max(0)
        M=A[:,K].transpose(1,0,2);dt=np.linalg.det(M);ok=np.abs(dt)>1e-40;x=np.full((len(K),7),-1.)
        x[ok]=np.linalg.solve(M[ok],np.ones((ok.sum(),7,1)))[...,0]
        r=np.abs(np.einsum('nij,nj->ni',M,x)-1).max(1)
        R[s]=(x.min(1)>-1e-7*np.abs(x).max(1))&(r<1e-5)&good[K].all(1)
    return nm,R
if __name__=="__main__":
    print(len(T),len(K),len(sh))
    with Pool(2) as P:
        for nm,R in P.imap(run,list(PF)):
            c=R.sum(0);o=np.argsort(-c)[:3];print(ST,nm,'uncovered by all',int((~R.any(1)).sum()),[(int(c[i]),[(''.join(map(str,T[t][0])),T[t][1]) for t in K[i]]) for i in o],flush=True)
            i=o[0];print('   misses',[sh[s] for s in range(len(sh)) if not R[s,i]][:12],flush=True)

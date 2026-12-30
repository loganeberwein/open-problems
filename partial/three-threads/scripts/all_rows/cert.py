"""window family for k rows: exact certificates in the limit l->infinity for fixed gaps. usage: cert.py k J seconds out.json gapset [random count]"""
from exlp import *
import json
if __name__=="__main__":
    k,J,tl,out=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),sys.argv[4];gs=eval(sys.argv[5]);n=k*(k-1)//2
    if len(sys.argv)>6:
        random.seed(4);pats=[(1,)*(k-1),(3,)*(k-1),tuple(range(1,k)),tuple(range(k-1,0,-1))]+[tuple(random.choice(gs) for _ in range(k-1)) for _ in range(int(sys.argv[6]))]
    else:pats=list(itertools.product(gs,repeat=k-1))
    pats=list(dict.fromkeys(pats));R=[];fail=[]
    for gp in pats:
        d=[sum(gp[i:]) for i in range(k-1)]+[0];g=glim(d);T=time.time();hit=None;o0=(k-1)/sum(gp);rd=random.Random(1)
        while time.time()-T<tl and not hit:
            sc=rd.choice((.6,.75,.9,1,1.1,1.3,1.6));ra=rd.choice((1.3,1.6,2,2.6,3.5));od=[o0*sc*ra**(j-(J-1)/2) for j in range(J)];nodes=[Q(0)]+[Q(round(100*o/(1+o)),100) for o in od]+[Q(1)]
            if len(set(nodes))<J+2:continue
            a=[0]+[max(0,round(n*(j/J)-k/2+rd.choice((-1,0,0,1)))) for j in range(1,J)]+[n-k]
            r=exact(g,k,nodes,a)
            if r and r[0]=='yes' and min(r[2])>0:hit=dict(gaps=gp,nodes=[str(x) for x in nodes],window=a,terms=r[1],coeffs=[str(x) for x in r[2]])
        (R.append(hit) if hit else fail.append(gp))
        json.dump(dict(k=k,certs=R,fail=fail),open(out,'w'))
    print(k,J,'patterns',len(pats),'certified',len(R),'not found',len(fail),fail[:5],flush=True)

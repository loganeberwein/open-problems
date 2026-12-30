"""refined polynomials F_{l,c} (last entry in corner c): pairwise compatible? <=> real-rooted and numbers of zeros in [x,0] differ by at most 1 for all x (Chudnovsky-Seymour)"""
from refined import *
import sys,time
def comp(ra,rb,eps=1e-11):
    ev=sorted([(z,0) for z in ra]+[(z,1) for z in rb],reverse=True);n=[0,0];i=0
    while i<len(ev):
        j=i
        while j<len(ev) and abs(ev[i][0]-ev[j][0])<=eps*max(1e-300,abs(ev[i][0])):n[ev[j][1]]+=1;j+=1
        i=j
        if abs(n[0]-n[1])>1:return False
    return True
if __name__=="__main__":
    R=collections.Counter();T=time.time()
    for n in range(2,int(sys.argv[1])+1):
        for k in range(1,n+1):
            for l in parts(n,k):
                f=F(l);r={c:roots(p) for c,p in f.items()}
                for a,b in itertools.combinations(sorted(f),2):
                    ok=r[a] is not None and r[b] is not None and comp(r[a],r[b]);R['compatible',ok]+=1;R['ordered <<',r[a] is not None and ilseq(r[b],r[a])]+=1
                    if not ok and R['compatible',False]<6:print('FAIL',l,a,b,f[a],f[b])
        print(n,dict(R),round(time.time()-T),flush=True)

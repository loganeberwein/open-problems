
import itertools,os,sys
from multiprocessing import Pool
from acc5c import run
from lrat2 import solve
def one(a):
    al,hp=a;R=run(3,5,al,hp,limit=1e9,retmodel=True);cl,nv=R;name=f"cert35/r3_m5_a{al}_{hp[0]}{hp[1]}";best=None
    for k in range(8):
        steps,use=solve(cl,nv,name,k);core=sorted(i for i in use if i<=len(cl));sz=sum(len(steps[i][1]) for i in use if i in steps)
        if best is None or sz<best[0]:
            ren={i:j+1 for j,i in enumerate(core)}
            for i in sorted(i for i in use if i in steps): ren[i]=len(ren)+1
            L=[f"{ren[i]} {' '.join(steps[i][0]+['0']+[str(ren[h]) for h in steps[i][1]])} 0\n" for i in sorted(use) if i in steps]
            best=(sz,[cl[i-1] for i in core],L)
        cl=[cl[i-1] for i in core]
    open(name+'.cnf','w').write(f"p cnf {nv} {len(best[1])}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in best[1]));open(name+'.lrat','w').writelines(best[2])
    for x in ('.t.cnf','.t.lrat'): os.remove(name+x)
    return al,hp,len(best[1]),len(best[2]),best[0]
if __name__=="__main__":
    os.makedirs('cert35',exist_ok=True);J=[]
    for a in (3,2,1):
        for hp in itertools.product(range(4),repeat=2):
            f=[c for c in hp if c>a]
            if f and f[0]!=a+1: continue
            if len(f)==2 and f[1]>a+2: continue
            J.append((a,hp))
    print(len(J))
    with Pool(2) as P:
        for x in P.imap_unordered(one,J): print(*x,flush=True)

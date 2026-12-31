"""Q2 at m=7: three high vertices of unlimited degree, all accessible, a=4 accessible classes (alpha=5), b=2."""
from cube import *
if __name__=="__main__":
    r=int(sys.argv[1]);T=time.time()
    for hp in itertools.combinations(range(1,5),3):
        c=Case(r,7,4,hp,(None,)*3);R=c.run(float(sys.argv[2]),images=60);print(r,hp,R[0],R[1:4] if R[0]!='COUNTEREXAMPLE' else R[2:],round(time.time()-T),flush=True)

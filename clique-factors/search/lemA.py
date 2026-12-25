# Lemma A (m=4,a=3): only the three basic moves, no hypothesis on the root (rooted form). Expect no surviving state.
import re,itertools
src=open('m4a3.py').read().split('if __name__')[0]
src=src[:src.index("    # push:")]+"    with Cadical153(bootstrap_with=cl) as s:\n        return H if s.solve() else None\n"
src=src.replace("    for v in range(n): cl+=CardEnc","    for v in range(k-1,n): cl+=CardEnc")  # root degrees unrestricted
exec(src)
from multiprocessing import Pool
if __name__=="__main__":
    J=[(k,kind,{2:a,3:b,4:c}) for k in (2,3,4,5,6,7) for kind in ('star','chain') for a,b,c in itertools.product((None,1,2,3),repeat=3) if max(sum(t==u for t in (a,b,c)) for u in (1,2))<=k and sum(t==3 for t in (a,b,c))<=k+1]
    with Pool(2) as p: R=p.starmap(solve,J)
    print(len(J),'cases, survivors',sum(r is not None for r in R),[j for j,r in zip(J,R) if r is not None][:5])

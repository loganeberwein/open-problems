"""three high vertices of unlimited degree: for which (a, placement) do counterexamples exist?  (a = number of accessible classes of size r, so alpha=a+1)"""
from cube import *
from valid import check
if __name__=="__main__":
    with Pool(2) as P:
        for r,m in ((2,5),(3,4),(3,5),(2,6)):
            ce=[];n=0
            for a in range(m-2,0,-1):
                for hp in places(m,a,3):
                    if list(hp)!=sorted(hp): continue
                    v=solve(P,r,m,a,hp,(None,)*3);n+=v[0]!='IMPOSSIBLE'
                    if v[0]=='COUNTEREXAMPLE': check(r,m,a,hp,(None,)*3,v[1]);ce.append((a,hp))
            exc=[x for x in ce if any(c not in x[1] for c in range(1,x[0]+1))]
            print((r,m),n,'placements; counterexamples (re-checked):',ce,'| with an accessible class without high vertex:',exc,flush=True)

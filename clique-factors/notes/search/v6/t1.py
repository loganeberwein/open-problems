from ex import *
import time
# sanity: (3,5) all placements must be UNSAT, and raising the bounds must give counterexamples where the old program found them
for hp,a in (((1,2),2),((2,1),2),((0,0),1),((1,1),1)):
    for M in (0,1):
        t=time.time();c=Case(3,5,a,hp,(6,5),maximal=bool(M),order=bool(M));print(hp,a,'new' if M else 'old',c.run(200)[:4],flush=True)
print('control unrestricted (1,2):',Case(3,5,2,(1,2),(None,None)).run(100)[0], 'bump', Case(3,5,2,(1,2),(7,6)).run(100)[0])

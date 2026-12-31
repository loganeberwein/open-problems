import ta2,itertools
from best import *
from near import Near
from ortools.sat.python import cp_model
def m(tt,conf,D,free,s=1,big=True):
    ta2.D=D;loc=dict(zip(sorted(D),tt));return ta2.solve(loc,conf,(),{},s,big,{},free=lambda x:free)
print('true bounds, S free:',{(c,''.join(t)):m(t,c,{2:7,3:6,4:5,5:5},True) for c in ('star','WV') for t in (('V','W','V','V'),('V','W','W','W'),('V','W','V','W'),('W','V','V','W'))})
for D in ({2:8,3:7},{2:7,3:7},{2:8,3:6},{2:9,3:8}):
    print(D,{(c,''.join(t),f):m(t,c,D,f) for c in ('star','WV') for t in (('V','W'),('W','V')) for f in (True,False)})
for bd in ((7,6),(6,6),(7,5),(8,7)):
    for r in (3,4): print(bd,r,[(hp,Near(r,5,2,hp,bd).run(60)[0]) for hp in ((1,2),(2,1))],flush=True)

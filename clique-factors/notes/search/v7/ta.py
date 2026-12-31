import types_a2 as T,itertools,time,sys
from multiprocessing import Pool
def f(j):
    g,conf,t,cap=j;loc=dict(zip((2,3,4,5),t));M,r=T.model(loc,conf,g,cap=cap);M.Maximize(r);S=T.cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=25
    st=S.Solve(M);return g,conf,''.join(t),S.StatusName(st),(int(S.Value(r)) if st in (2,4) else None),(None if st==3 else int(S.BestObjectiveBound())),round(S.WallTime(),1)
if __name__=="__main__":
    J=[(g,c,t,60) for g in (True,False) for c in ('star','WV') for t in itertools.product('VWB',repeat=4) if t[2]<=t[3]]
    A=time.time();R=[]
    with Pool(2) as P:
        for x in P.imap(f,J):
            R.append(x)
            if x[5]: print(x,flush=True)
    print(len(R),time.time()-A)

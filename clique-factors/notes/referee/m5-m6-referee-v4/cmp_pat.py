import sys,pickle,time; sys.path.insert(0,'/home/claude/m6')
from multiprocessing import Pool
from ortools.sat.python import cp_model as cp
import inspect,ip
src=inspect.getsource(ip.solve)
src=src.replace("def solve(a):\n    m,pl,K=a;","def enum(a):\n    m,pl,K,RR=a;").split("    M.Maximize(r)")[0]+'''
    M.Add(r==RR); by={}
    for t,_,v in ys: by.setdefault(t,[]).append(v)
    T=list(by); cv={t:M.NewIntVar(0,RR+1,'') for t in T}
    for t in T: M.Add(cv[t]==sum(by[t]))
    out=[];S=cp.CpSolver();S.parameters.num_workers=1
    while S.Solve(M) in (2,4):
        z={t:S.Value(cv[t]) for t in T};out.append(frozenset((t,v) for t,v in z.items() if v));ne=[]
        for t in T:
            a_=M.NewBoolVar('');b_=M.NewBoolVar('');M.Add(cv[t]>=z[t]+1).OnlyEnforceIf(a_);M.Add(cv[t]<=z[t]-1).OnlyEnforceIf(b_);ne+=[a_,b_]
        M.AddBoolOr(ne)
    return out
'''
ns=dict(vars(ip)); exec(src,ns); enum=ns['enum']
def job(x):
    m,l,r,S=x; pl=tuple(0 if q==m-2 else q+1 for q in l); mine=set(enum((m,pl,True,r))); th={frozenset(s.items()) for s in S}; return len(mine),len(th),len(mine-th),len(th-mine)
if __name__=='__main__':
    for m in (5,6):
        P=pickle.load(open(f'pat{m}.pkl','rb'));t=time.time()
        with Pool(2) as p: O=p.map(job,[(m,l,r,S) for l,r,S in P],chunksize=4)
        print('m',m,'mine',sum(o[0] for o in O),'author',sum(o[1] for o in O),'only mine',sum(o[2] for o in O),'only author',sum(o[3] for o in O),round(time.time()-t))
        # placements complete up to renaming classes and the last two high vertices
        import itertools as it
        have={l for l,r,S in P};c=m-2
        def can(t):
            q={c:c};k=[]
            for v in t:
                if v not in q:q[v]=len(q)-1
                k.append(q[v])
            return tuple(k)
        miss=[t for t in it.product(range(c+1),repeat=m-1) if can(t) not in have and can(t[:-2]+(t[-1],t[-2])) not in have];print('   placements not covered:',len(miss))

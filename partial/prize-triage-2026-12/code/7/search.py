import sys, time, multiprocessing as mp
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
def sigma(n): return sum(divisors(n))

def solve(N):
    t=time.time()
    ds=[d for d in divisors(N) if d>1]
    pool=IDPool(); var={}
    clauses=[]
    for d in ds:
        vs=[pool.id((d,r)) for r in range(d)]
        for r in range(d): var[(d,r)]=vs[r]
        # at most one residue per modulus (distinct moduli)
        enc=CardEnc.atmost(lits=vs,bound=1,vpool=pool,encoding=EncType.seqcounter)
        clauses+=enc.clauses
    for x in range(N):
        clauses.append([var[(d,x%d)] for d in ds])
    # symmetry breaking: translation by CRT; fix modulus 3 residue 0 if 3|N  (translation x->x+c shifts class mod 3 to 0)
    if N%3==0: clauses.append([var[(3,0)]]) if False else None
    s=Cadical153(bootstrap_with=clauses)
    r=s.solve()
    model=None
    if r:
        m=set(l for l in s.get_model() if l>0)
        model=[(d,rr) for d in ds for rr in range(d) if var[(d,rr)] in m]
    return N,r,model,time.time()-t

if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    cands=[n for n in range(lo,hi+1,2) if sigma(n)>=2*n]
    print(len(cands),"odd abundant/perfect candidates",flush=True)
    with mp.Pool(2) as p:
        for N,r,model,t in p.imap_unordered(solve,cands):
            print(N,"SAT" if r else "UNSAT",round(t,1),flush=True)
            if r:
                open(f"found_{N}.txt","w").write(repr(model)); 

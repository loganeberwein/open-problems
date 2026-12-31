"""Step test for Theorem D-type bounds (k-uniform, Delta<=3, m=2tau-1): enumerate every split of a minimal
counterexample H at a degree-3 vertex v (Lemma 4.1 of the paper) allowed by the filters, and report survivors.
Classes: odd m<=9 exact; ('r',j) = any m>=11 with m = j mod 3.  Filters (each a flag):
  HALL      Lemma 2.2(ii)                                  [proved, Lean: lemmaB]
  PAIR      pair gadget, Lemma 4.3 / rule (T)              [proved in paper]
  LEAF      single-edge component: separated traces disjoint, cliques of separated traces total <= k [proved]
  THREE     exact 3-edge component check (generalises Lemma 5.3)  [exact enumeration; proof = Lemma 5.3 style]
  REAL      exact realizability of components with m in {3,5,7} (realize.py, CP-SAT)   [computational, exact]
  TRIPLE    three-class exchange gadget (cost/gadget below)  [NOT PROVED - off by default]
"""
import itertools, sys, json, os, time
from functools import lru_cache
from realize import realizable
k=None; L=None; FL=None; T3=None
def configure(k_, tab, flags):
    global k,L,FL,T3
    k=k_; FL=dict(flags); T3=3*((3*k+1)//2)-3*k
    L=dict(tab); L[1]=2*k; L[3]=T3
    for f in (cost,gadget,three,realizable): f.cache_clear()
resm=lambda c: c%3 if isinstance(c,int) else c[1]
def add(c,t):
    if isinstance(c,int):
        m=c+t
        return m if m<=9 else ('r',m%3)
    return ('r',(c[1]+t)%3)
def sumcls(cs,t):
    if all(isinstance(c,int) for c in cs):
        m=sum(cs)+t; return m if m<=9 else ('r',m%3)
    return ('r',(sum(map(resm,cs))+t)%3)
CL=[1,3,5,7,9]+[('r',j) for j in range(3)]
@lru_cache(None)
def cost(y1,y2,y3,E1):
    """min sum(3-deg) over new vertices: Y_j has y_j new vertices, E0 has k; new vertex types subset of {1,2,3} or {0,j}
       or {0}; {0,1} allowed only if E1.  Criticality: some vertex in Y2&Y3 (and if E1, in every pair), E0 meets Y2,Y3 (and Y1 if E1)."""
    if min(y1,y2,y3)<1: return None
    best=None
    for e1 in range(1 if E1 else 0,(min(y1,k) if E1 else 0)+1):
        for e2 in range(1,min(y2,k-e1)+1):
            for e3 in range(1,min(y3,k-e1-e2)+1):
                e0=k-e1-e2-e3
                r=[y1-e1,y2-e2,y3-e3]
                t=min(r); 
                for t in range(max(0,t-1),t+1):
                    s=[x-t for x in r]; tot=sum(s); M=max(s)
                    if M*2<=tot: p=tot//2; sg=tot%2
                    else: p=tot-M; sg=2*M-tot
                    # need a vertex in Y2&Y3 (E1: common vertex in each pair -> ask t>=1)
                    if t<1: continue
                    c=(e1+e2+e3)+2*e0+p+2*sg
                    if best is None or c<best: best=c
    return best
def pairBad(D,c,mu): return D+k-3*min(mu,k-1) < L[add(c,2)]
@lru_cache(None)
def gadget(D,c,a1,a2,a3,E1):
    a=[min(x,k-1) for x in (a1,a2,a3)]
    q=cost(k-a[0],k-a[1],k-a[2],E1)
    return q is not None and D+q-sum(a) < L[add(c,4)]
def match(comps,cons,tr):
    if not cons: return True
    if len(comps)<len(cons): return False
    l=cons[0]
    return any(tr[i][l]>0 and match([c for c in comps if c!=i],cons[1:],tr) for i in comps)
def compositions(total,parts):
    if parts==1: yield (total,); return
    for x in range(total+1):
        for y in compositions(total-x,parts-1): yield (x,)+y
# three-edge components: parts 12,13,23,1,2,3
PT=[(0,1),(0,2),(1,2),(0,),(1,),(2,)]
conf=[[len(set(x)|set(y))==3 for y in PT] for x in PT]
@lru_cache(None)
def three(D,t,U):
    """can a 3-edge component with this D carry traces of sizes t, pairs in U unmeetable, degrees <=3?"""
    n=(D+3*k)//3; T=[l for l in range(len(t)) if t[l]>0]
    for p in itertools.product(range(k),repeat=3):
        s=[k-p[0]-p[1],k-p[0]-p[2],k-p[1]-p[2]]
        if min(s)<0 or sum(p)+sum(s)!=n: continue
        size=list(p)+s
        # place traces one at a time: counts per part
        def rec(i,used,sup):
            if i==len(T): return True
            l=T[i]
            allowed=[q for q in range(6) if size[q]>0 and all(((min(l,o),max(l,o)) not in U) or not any(conf[q][x] for x in sup[o]) for o in sup)]
            def fill(j,left,u,mine):
                if left==0: return rec(i+1,u,{**sup,l:mine})
                if j==len(allowed): return False
                q=allowed[j]; 
                clq=sum(used[o][q] for o in sup if (min(l,o),max(l,o)) in U)
                tot=sum(used[o][q] for o in sup)
                cap=min(size[q], size[q]-0, (1 if q<3 else 2)*size[q]-tot)
                mx=[size[q]-used[o][q] for o in sup if (min(l,o),max(l,o)) in U]
                cap=min([cap]+mx)
                for x in range(min(cap,left),-1,-1):
                    uu={**u}; row=list(uu[l]); row[q]=x; uu[l]=row
                    if fill(j+1,left-x,uu,mine|({q} if x else set())): return True
                return False
            return fill(0,t[l],{**used,l:[0]*6},frozenset())
        if rec(0,{},{}): return True
    return False
def run(r):
    p=r+2; q=3+r; size=[k-1]*3+[k]*r
    Dmin=min(L.values())
    for cH in [5,7,9]+[('r',j) for j in range(3)]:
        for D in range(0,L[cH]):
            if (D+k*resm(cH))%3: continue
            tot=D+3*k-3+k*r
            opts=[(d,c) for c in CL for d in range(L[c],tot+1) if (d+k*resm(c))%3==0 and (c!=1 or d==2*k)]
            for iso in range(0,(tot-p*Dmin)//3+1 if tot>=p*Dmin else 0):
                rest=tot-3*iso
                types=[t for s in(1,2,3) for t in itertools.combinations(range(q),s)]
                red=set()
                for tt in itertools.combinations_with_replacement(types,iso):
                    s=list(size)
                    for t in tt:
                        for l in t: s[l]-=1
                    if min(s)>=0 and s[0]<=s[1]<=s[2] and all(s[i]<=s[i+1] for i in range(3,q-1)): red.add(tuple(s))
                for cs in itertools.combinations_with_replacement(opts,p):
                    if sum(c[0] for c in cs)!=rest: continue
                    sc=sumcls([c[1] for c in cs],3+r)
                    if sc!=cH: 
                        continue
                    for s in red: yield cH,D,iso,cs,s
def analyse(cs,s,DH=None,first=None):
    p=len(cs); q=len(s); N=list(range(q)); P=list(range(p))
    caps=[cs[i][0] for i in P]          # ROWCAP: total trace at C <= D(C)  [proved: sum over x in C of 3-d_C(x)]
    if FL.get('LEAF') :
        caps=[min(caps[i],k) if cs[i][1]==1 else caps[i] for i in P]
    def capcomp(total,cap,i=0):
        if i==len(cap)-1:
            if total<=cap[i]: yield (total,)
            return
        for x in range(min(total,cap[i]),-1,-1):
            for rest in capcomp(total-x,cap,i+1): yield (x,)+rest
    def cols_dfs(l,cap,acc):
        if l==q: yield tuple(acc); return
        for c in (capcomp(s[l],cap) if (l>0 or first is None) else [tuple(first)]):
            if l>0 and l!=3 and s[l]==s[l-1] and acc[-1]>c: continue
            yield from cols_dfs(l+1,[cap[i]-c[i] for i in P],acc+[c])
    for cols in cols_dfs(0,caps,[]):
        tr=[[cols[l][i] for l in N] for i in P]
        if check_matrix(cs,s,DH,tr): yield tr

def check_matrix(cs,s,DH,tr):
    p=len(cs); q=len(s); N=list(range(q)); P=list(range(p))
    if FL['HALL'] and any(sum(any(tr[i][l]>0 for i in P if u>>i&1) for l in N)<bin(u).count('1')+1 for u in range(1,1<<p)): return False
    ok=True
    for i in P:
        D,c=cs[i]; tc=[l for l in N if tr[i][l]>0]; U=set()
        for a,b in itertools.combinations(tc,2):
            if match([j for j in P if j!=i],[l for l in N if l not in(a,b)],tr):
                U.add((a,b)); U.add((b,a))
                if (FL['PAIR'] and c!=1 and pairBad(D,c,min(tr[i][a],tr[i][b]))) or (FL['LEAF'] and c==1 and (tr[i][a]+tr[i][b]>k or 3*min(tr[i][a],tr[i][b])>3*(k//2))): ok=False;break
        if not ok: break
        if c==1 and FL['LEAF']:
            for sz in range(3,len(tc)+1):
                for cl in itertools.combinations(tc,sz):
                    if all(x in U for x in itertools.permutations(cl,2)) and sum(tr[i][l] for l in cl)>k: ok=False
        if FL['THREE'] and c==3 and ok and not three(D,tuple(tr[i]),frozenset(x for x in U if x[0]<x[1])): ok=False
        if not ok: break
        if FL['REAL'] and isinstance(c,int) and 3<=c<=FL.get('REAL_MAX_M',5):
            tc2=[l for l in N if tr[i][l]>0]; pos={l:j for j,l in enumerate(tc2)}
            Up=tuple(sorted({(pos[a],pos[b]) for (a,b) in U if a<b}))
            if not realizable(k,c,D,tuple(tr[i][l] for l in tc2),Up): ok=False; break
        # exchange replaces everything but C_i by 4 edges: needs those to be more than 4
        # EXCH: Lemma 4.5 (proved, r=0): replace C_i (m>=3) by one new edge; H' is connected critical tight,
        # m(H')=m(other)+4, D(H')=D(H)-D(C_i)+2k+3*max(0,sum a - k)  must be >= L(m(H')).
        if FL.get('EXCH',True) and p==2 and c!=1 and DH is not None:
            o=cs[1-i][1]; ssum=sum(tr[i])
            if DH-D+2*k+3*max(0,ssum-k) < L[add(o,4)]: ok=False; break
        if FL['TRIPLE'] and (p>2 or cs[1-i][1]!=1):
            for col in itertools.product((0,1,2,3),repeat=len(tc)):
                cl=[[l for l,x in zip(tc,col) if x==j] for j in range(3)]
                if sum(1 for x in cl if x)<2: continue
                X=lambda i,j: all((a,b) in U for a in cl[i] for b in cl[j])
                if not(X(0,1) and X(0,2)): continue
                z=[max([tr[i][l] for l in x],default=0) for x in cl]
                if (X(1,2) and gadget(D,c,*z,True)) or gadget(D,c,*z,False): ok=False;break
        if not ok: break
    return ok


def first_columns(cs,s):
    """all possible traces of the first constraint (used to split one item over several workers)"""
    caps=[cs[i][0] for i in range(len(cs))]
    caps=[min(caps[i],k) if cs[i][1]==1 else caps[i] for i in range(len(cs))]
    def capcomp(total,cap,i=0):
        if i==len(cap)-1:
            if total<=cap[i]: yield (total,)
            return
        for x in range(min(total,cap[i]),-1,-1):
            for rest in capcomp(total-x,cap,i+1): yield (x,)+rest
    return list(capcomp(s[0],caps))

def analyse_cp(cs,s,DH=None,first=None):
    """Same output as analyse(): CP-SAT enumerates the trace matrices that satisfy column sums, ROWCAP, HALL,
    PAIR and LEAF (all aux variables exactly determined, so no duplicates), then check_matrix applies every filter."""
    from ortools.sat.python import cp_model
    p=len(cs); q=len(s); N=list(range(q)); P=list(range(p))
    M=cp_model.CpModel()
    caps=[min(cs[i][0],k) if cs[i][1]==1 else cs[i][0] for i in P]
    tr=[[M.NewIntVar(0,min(s[l],caps[i]),'') for l in N] for i in P]
    t=[[M.NewBoolVar('') for l in N] for i in P]
    for i in P:
        M.Add(sum(tr[i])<=caps[i])
        for l in N:
            M.Add(tr[i][l]>=1).OnlyEnforceIf(t[i][l]); M.Add(tr[i][l]==0).OnlyEnforceIf(t[i][l].Not())
    for l in N: M.Add(sum(tr[i][l] for i in P)==s[l])
    if first is not None:
        for i in P: M.Add(tr[i][0]==first[i])
    def OR(lits):
        y=M.NewBoolVar(''); M.AddBoolOr(lits).OnlyEnforceIf(y); M.AddBoolAnd([x.Not() for x in lits]).OnlyEnforceIf(y.Not()); return y
    def AND(lits):
        y=M.NewBoolVar(''); M.AddBoolAnd(lits).OnlyEnforceIf(y); M.AddBoolOr([x.Not() for x in lits]).OnlyEnforceIf(y.Not()); return y
    if FL['HALL']:
        for u in range(1,1<<p):
            U=[i for i in P if u>>i&1]
            M.Add(sum(OR([t[i][l] for i in U]) for l in N)>=len(U)+1)
    sep={}
    for i in P:
        others=[j for j in P if j!=i]
        for a_,b_ in itertools.combinations(N,2):
            rest=[l for l in N if l not in (a_,b_)]
            gs=[AND([t[j][l] for j,l in zip(others,perm)]) for perm in itertools.permutations(rest)] if others else []
            sep[i,a_,b_]=OR(gs) if gs else None
    for i in P:
        D,c=cs[i]
        for a_,b_ in itertools.combinations(N,2):
            sv=sep[i,a_,b_]
            if sv is None: continue
            en=[sv,t[i][a_],t[i][b_]]
            mn=M.NewIntVar(0,k*3,''); M.AddMinEquality(mn,[tr[i][a_],tr[i][b_]])
            if c==1:
                if FL['LEAF']:
                    M.Add(tr[i][a_]+tr[i][b_]<=k).OnlyEnforceIf(en); M.Add(mn<=k//2).OnlyEnforceIf(en)
            elif FL['PAIR']:
                B=D+k-L[add(c,2)]
                if B//3 < k-1: M.Add(mn<=B//3).OnlyEnforceIf(en)
        if c==1 and FL['LEAF']:
            for sz in range(3,q+1):
                for cl in itertools.combinations(N,sz):
                    if any(sep[i,x,y] is None for x,y in itertools.combinations(cl,2)): continue
                    en=[t[i][l] for l in cl]+[sep[i,x,y] for x,y in itertools.combinations(cl,2)]
                    M.Add(sum(tr[i][l] for l in cl)<=k).OnlyEnforceIf(en)
    # column symmetry: consecutive equal-size constraints (not across the P/R boundary) lex nondecreasing
    for l in range(1,q):
        if l!=3 and s[l]==s[l-1] and not (first is not None and l==1 and False):
            x=[tr[i][l-1] for i in P]; y=[tr[i][l] for i in P]; e=None
            for j in P:
                if e is None: M.Add(x[j]<=y[j])
                else: M.Add(x[j]<=y[j]).OnlyEnforceIf(e)
                eq=M.NewBoolVar(''); M.Add(x[j]==y[j]).OnlyEnforceIf(eq); M.Add(x[j]!=y[j]).OnlyEnforceIf(eq.Not())
                e=eq if e is None else AND([e,eq])
    class CB(cp_model.CpSolverSolutionCallback):
        def __init__(s_): super().__init__(); s_.sols=[]
        def on_solution_callback(s_): s_.sols.append([[s_.Value(tr[i][l]) for l in N] for i in P])
    S_=cp_model.CpSolver(); S_.parameters.enumerate_all_solutions=True; S_.parameters.num_workers=1
    cb=CB(); st=S_.Solve(M,cb)
    assert st in (cp_model.OPTIMAL,cp_model.INFEASIBLE), S_.StatusName(st)
    for T_ in cb.sols:
        if check_matrix(cs,s,DH,T_): yield T_

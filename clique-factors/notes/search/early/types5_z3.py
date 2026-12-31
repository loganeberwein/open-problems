# Same integer programs as types5.py, solved by z3 (exact linear integer arithmetic) with NO upper bound on r or on any count that types5.py bounds only artificially.
import z3,itertools,types as T
class Bo:
    def __init__(s,n): s.b=z3.Bool(n);s.e=z3.If(s.b,1,0)
class CM:
    n=0
    def __init__(s): s.c=[]
    def NewIntVar(s,a,b,n):
        CM.n+=1;v=z3.Int(f'{n}_{CM.n}');s.c.append(v>=a)
        if b<1000: s.c.append(v<=b)
        return Ex(v)
    def NewBoolVar(s,n): CM.n+=1;return Ex(None,z3.Bool(f'{n}_{CM.n}'))
    def Add(s,c): return Pend(s,c)
    def AddBoolOr(s,l): return Pend(s,z3.Or([x.B() for x in l]))
    def AddBoolAnd(s,l): return Pend(s,z3.And([x.B() for x in l]))
    def AddImplication(s,a,b): s.c.append(z3.Implies(a.B(),b.B()))
class Pend:
    def __init__(p,m,c): p.m=m;p.i=len(m.c);m.c.append(c if not isinstance(c,bool) else z3.BoolVal(c));p.c=m.c[p.i]
    def OnlyEnforceIf(p,l):
        l=l if isinstance(l,list) else [l];p.m.c[p.i]=z3.Implies(z3.And([x.B() for x in l]),p.c);return p
def val(x): return x.V() if isinstance(x,Ex) else x
class Ex:
    def __init__(s,v,b=None): s.v=v;s.b=b
    def V(s): return s.v if s.b is None else z3.If(s.b,1,0)
    def B(s): return s.b
    def Not(s): return Ex(None,z3.Not(s.b))
    def __add__(s,o): return Ex(s.V()+val(o))
    __radd__=__add__
    def __sub__(s,o): return Ex(s.V()-val(o))
    def __rsub__(s,o): return Ex(val(o)-s.V())
    def __mul__(s,o): return Ex(s.V()*val(o))
    __rmul__=__mul__
    def __le__(s,o): return s.V()<=val(o)
    def __ge__(s,o): return s.V()>=val(o)
    def __eq__(s,o): return s.V()==val(o)
    __hash__=object.__hash__
    def Name(s): return str(s.v if s.b is None else s.b)
class CS:
    class parameters: pass
    def Solve(s,M):
        S=z3.Solver();S.set('timeout',300000);S.add(M.c);r=S.check();s.m=S.model() if r==z3.sat else None;return {'sat':'FEASIBLE','unsat':'INFEASIBLE'}.get(str(r),'UNKNOWN')
    def StatusName(s,q): return q
    def Value(s,v): return s.m.eval(v.V(),model_completion=True).as_long()
import types5
types5.cp_model=T.SimpleNamespace(CpModel=CM,CpSolver=CS)
INF=10**9     # >=1000: treated as "no upper bound"
from collections import Counter
C=Counter()
for role in ('A1','A2'):
    for ex in (False,True): C[types5.solve(4,INF,ex,False,role)[0]]+=1
for shape,wh in (('chain',('W','C')),('chain',('C','W')),('chain',('W','W')),('chain',('C','C')),('star',('W','C')),('star',('W','W'))):
    for e in itertools.product('pnzm',repeat=2):
        if any((e[g]=='z' and shape=='chain' and wh[g]=='W') or (e[g]=='m' and not(shape=='chain' and wh[g]=='C')) for g in (0,1)): continue
        C[types5.normalB(4,INF,shape,wh,e)[0]]+=1
print('z3, r>=4, no upper bound:',dict(C))
print('control r=3:',types5.solve(3,3,False,False,'A1')[0])

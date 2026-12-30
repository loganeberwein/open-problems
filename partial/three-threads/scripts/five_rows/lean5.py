"""writes Lean certificates for the cells of five-row-cells.json (at most four free variables, manifestly nonnegative numerators).
usage: python3 lean5.py cells.json outdir [maxterms]"""
import json,sys,types,time,signal
def _h(*a):raise TimeoutError
signal.signal(signal.SIGALRM,_h)
sys.setrecursionlimit(100000)
src=open('eng2.py').read()
src=src.replace("res.append(len(q[0].coeffs()))","res.append(1);OUT.append((t,q[0],{k:(fac[k],e) for k,e in list(_.items())+[(K(D if sd>0 else -D),1)]}))")
src=src.replace("res.append(len(q.coeffs()))","res.append(1);OUT.append((t,q,{k:(fac[k],e) for k,e in _.items()}))")
E2=types.ModuleType('e2');E2.OUT=[];exec(src,E2.__dict__)
from engine import Cell,sign
from flint import fmpz_mpoly_ctx
def tl(x):return tuple(x) if isinstance(x,list) else x
def nest(t,n):
    if n==0:return str(t.get((),0))
    if not t:return '[]'
    d=max(k[-1] for k in t);by={}
    for k,v in t.items():by.setdefault(k[-1],{})[k[:-1]]=v
    return '['+','.join(nest(by.get(i,{}),n-1) for i in range(d+1))+']'
def dic(p):return {tuple(int(x) for x in k)+(0,)*(4-len(k)):int(v) for k,v in zip(p.monoms(),p.coeffs())}
def S(p):
    d=dic(p);return '('+nest({k:v for k,v in d.items() if v>0},4)+', '+nest({k:-v for k,v in d.items() if v<0},4)+')'
def total(p,r):   # value of |p| at a point (sum of positive and negative parts)
    s=0
    for k,v in dic(p).items():
        t=abs(v)
        for a,b in zip(k,r):t*=b**a
        s+=t
    return s
def split(p,r):
    a=b=0
    for k,v in dic(p).items():
        t=abs(v)
        for q,s in zip(k,r):t*=s**q
        if v>0:a+=t
        else:b+=t
    return a,b
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sub(a,b):return (a[0]+b[1],a[1]+b[0])
def det5(L,m):   # mirror of det5E
    c=lambda n:(n,0)
    def en(i,j):
        p=(1,0)
        for s in range(1,j):p=mul(p,sub(add(m,c(i)),c(s)))
        for s in range(j+1,6):p=mul(p,add(sub(L[i-1],c(i)),c(s)))
        return p
    def dt(i,cols):
        if i==6:return (1,0)
        r=(0,0)
        for k,j in enumerate(cols):
            t=mul(en(i,j),dt(i+1,cols[:k]+cols[k+1:]));r=sub(r,t) if k%2 else add(r,t)
        return r
    return dt(1,(1,2,3,4,5))
def certify(c):
    L=[tuple(x) for x in c['cell']];k=len(L[0])-1
    if k>4:return None,'more than four variables'
    if c['terms']==[[]]:return None,'product'
    f=[tl(x) for x in c['forced']];F=dict(par={a:tuple(tl(y) for y in v) for a,v in c['par'].items()},base=[tl(x) for x in c['base']],terms=[[tl(x) for x in t] for t in c['terms']])
    E2.OUT=[];E2.__dict__['OUT']=E2.OUT;cell=Cell(L);ok,why=E2.prove(L,f,F,cell)
    if not ok:return None,str(why)
    den={}
    for t,q,d in E2.OUT:
        for a,(p,e) in d.items():
            if a not in den or den[a][1]<e:den[a]=(p,e)
    D=cell.one;N=[cell.zero]*len(F['terms'])
    for p,e in den.values():D*=p**e
    for t,q,d in E2.OUT:
        for a,(p,e) in den.items():q=q*p**(e-(d[a][1] if a in d else 0))
        N[t]=q
    g=D
    for q in N:g=g.gcd(q)
    if sign(D)==-1:D=-D;N=[-q for q in N]
    if g!=1:
        if any(x<0 for x in g.coeffs()):g=-g
        D2,N2=divmod(D,g)[0],[divmod(q,g)[0] for q in N]
        if all(x>0 for x in D2.coeffs()) and all(all(x>0 for x in q.coeffs()) for q in N2):D,N=D2,N2
    if sign(D)!=1 or any(x<0 for q in N for x in q.coeffs()):
        BAD[0]=sum(1 for q in N+[D] for x in q.coeffs() if x<0);return None,'not manifestly nonnegative'
    node=lambda x:E2.node(cell,x,F['par'])
    return dict(L=cell.l,D=D,N=N,forced=[node(('L',)+x if isinstance(x,tuple) else x) for x in f],terms=[[node(x) for x in t] for t in F['terms']]),None
def subcells(c,depth=0):
    """certificates for a cell, split further until all numerators have nonnegative coefficients"""
    from cells5 import splits
    z,why=certify(c)
    if z is not None:return [(c,z)],None
    if why!='not manifestly nonnegative' or depth>=7:return None,why
    best=None
    for nm,(A,B) in splits([tuple(x) for x in c['cell']]):
        r=[]
        for Y in (A,B):
            k=len(Y[0])-1;d=dict(c,cell=[list(y) for y in Y]) if k else None
            if d is None:r.append((0,None,None));continue
            z,w=certify(d);r.append((0 if z else BAD[0]+1,d,z))
        v=(sum(x[0] for x in r),nm[0]=='0')
        if best is None or v<best[0]:best=(v,r,(A,B))
    out=[]
    for (b,d,z),Y in zip(best[1],best[2]):
        if d is None:out.append((dict(c,cell=[list(y) for y in Y]),None))   # a single shape
        elif z is not None:out.append((d,z))
        else:
            r,w=subcells(d,depth+1)
            if r is None:return None,w
            out+=r
    return out,None
BAD=[0]
def point(z):
    def val(r):
        m=(r[4],0);q=r[:4];lhs=mul(split(z['D'],q),det5([split(x,q) for x in z['L']],m));s=(0,0)
        for n,t in zip(z['N'],z['terms']):
            p=split(n,q)
            for a,b in t:p=mul(p,add(split(a,q),mul(split(b,q),m)))
            s=add(s,p)
        for a,b in z['forced']:s=mul(s,add(split(a,q),mul(split(b,q),m)))
        return lhs,s
    r=[1]*5
    for j in range(5):a,b=val(r);r[j]=1<<(sum(a)+sum(b)).bit_length()
    a,b=val(r);assert a[0]+b[1]==a[1]+b[0],'identity'
    return [x.bit_length()-1 for x in r],a[0].bit_length()
def lean(z,nm):
    r,b=point(z);fc=lambda v:'['+', '.join('(%s, %s)'%(S(a),S(q)) for a,q in v)+']'
    return b,'def %s : Cell5 where\n  l := (%s)\n  D := %s\n  forced := %s\n  terms := [%s]\ntheorem %s_ok : %s.ok %s = true := by decide +kernel\n'%(nm,', '.join(map(S,z['L'])),S(z['D']),fc(z['forced']),',\n    '.join('(%s, %s)'%(S(n),fc(t)) for n,t in zip(z['N'],z['terms'])),nm,nm,' '.join('(2^%d)'%x for x in r))
HEAD='''import PolyCheck5
/- GENERATED by scripts/lean5.py from five-row-cells.json. Core Lean 4.36.0, no Mathlib. -/
open PolyCheck
namespace FiveRow
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
'''
if __name__=="__main__":
    J=json.load(open(sys.argv[1]));out=__import__('os').path.abspath(sys.argv[2]);mx=int(sys.argv[3]) if len(sys.argv)>3 else 10**9;done=[];skip={};single=[];cov=[]
    KM=int(sys.argv[4]) if len(sys.argv)>4 else 4
    I0=int(sys.argv[6]) if len(sys.argv)>6 else 0   # first cell index
    for i,c in enumerate(J['cells']):
        if i<I0:continue
        if len(c['cell'][0])-1>KM:skip.setdefault('variables',[]).append(i);continue
        signal.alarm(int(sys.argv[5]) if len(sys.argv)>5 else 60)
        try:r,why=subcells(c)
        except TimeoutError:r,why=None,'time'
        finally:signal.alarm(0)
        if r is None:skip.setdefault(why,[]).append(i);continue
        if any(z and sum(len(q.coeffs()) for q in z['N'])>mx for _,z in r):skip.setdefault('large',[]).append(i);continue
        txt=''
        for j,(d,z) in enumerate(r):
            if z is None:single.append(([x[0] for x in d['cell']],i));continue
            b,t=lean(z,'c%03d_%d'%(i,j));txt+=t;done.append((i,j,sum(len(q.coeffs()) for q in z['N']),b));cov.append(d['cell'])
        open(out+'/FiveRow%03d.lean'%i,'w').write(HEAD+txt+'end FiveRow\n')
    json.dump(dict(cells=cov,single=single),open(out+'/lean-cells%s.json'%(I0 or '')+'','w'))
    print('certificates',len(done),'skipped',{k:v for k,v in skip.items()});print(done)

# m=5, a=2, chain W->U, x2 in W, x3 in B, U normal. Integer program over vertex types; r is a variable.
import sys,itertools
from ortools.sat.python import cp_model
def solve(rmin,rmax,x2exit,minr=False,role='A1',alpha=True):
    # role A1: x2 in W (degree<=6), x3 in B (<=5).  role A2: x3 in W (<=5), x2 in B (<=6, never solo in W)
    dW,dB=(6,5) if role=='A1' else (5,6);LM=dB-2
    M=cp_model.CpModel();V=lambda n,a=0,b=3000000:M.NewIntVar(a,b,n)
    r=V('r',rmin,rmax)
    # pairs by (W mode, U mode); W: P shared normal, D two normals, X x2 covers both, H x2 covers one
    pr={(w,u):V(f'pr{w}{u}') for w in 'PDXH' for u in 'PD'}
    if alpha: M.Add(pr['P','P']==0)
    # leaves of x3: W by normal / x2 ; U: own partner / shared with x3
    lf={(w,u):V(f'lf{w}{u}',0,LM) for w in 'nx' for u in 'sL'}
    M.Add(lf['n','L']+lf['x','L']<=1);ell=sum(lf.values())
    # isolated normals: (W,U) W: n solo normal, x solo x2, N non-solo ; U: s solo, N non-solo
    iso={(w,u):V(f'iso{w}{u}') for w in 'nxN' for u in 'sN'};M.Add(iso['N','N']==0);I=sum(iso.values())
    # x3
    nW=V('nW3',1,dB);nU=V('nU3',1,dB);M.Add(ell+nW+nU<=dB)
    x3sW=M.NewBoolVar('x3soloW');M.Add(nW==1).OnlyEnforceIf(x3sW);M.Add(nW>=2).OnlyEnforceIf(x3sW.Not())   # then partner is x2
    x3sU=M.NewBoolVar('x3soloU')
    if role=='A2': M.Add(x3sW==0);M.Add(nU==1).OnlyEnforceIf(x3sU);M.Add(nU>=2).OnlyEnforceIf(x3sU.Not())
    M.Add(lf['n','L']+lf['x','L']==0).OnlyEnforceIf(x3sU.Not())
    P=sum(pr.values());M.Add(2*r+1==1+ell+I+2*P)
    # bad vertex: l=3, I=1  (x3 solo both sides)
    bad=M.NewBoolVar('bad');e3=M.NewBoolVar('');M.Add(ell==3).OnlyEnforceIf(e3);M.Add(ell<=2).OnlyEnforceIf(e3.Not())
    i1=M.NewBoolVar('');i0=M.NewBoolVar('');M.Add(I==1).OnlyEnforceIf(i1);M.Add(I==0).OnlyEnforceIf(i0);M.Add(I>=2).OnlyEnforceIf([i1.Not(),i0.Not()]);M.AddBoolOr([i1.Not(),i0.Not()])
    M.AddBoolAnd([e3,i1]).OnlyEnforceIf(bad);M.AddBoolOr([e3.Not(),i1.Not(),bad])
    # state balance: star imbalance l-1 <= I+1
    M.Add(ell-1<=I+1)
    # x2
    jx=V('jx',0,6);xa=M.NewBoolVar('x3nonsoloN2');M.AddImplication(xa,x3sW.Not())
    k=pr['X','P']+pr['X','D'];h=pr['H','P']+pr['H','D'];lx=lf['x','s']+lf['x','L'];ix=iso['x','s']+iso['x','N']
    M.Add(jx<=iso['N','s']);c2=2*k+h+lx+ix+x3sW;N2=c2+jx+xa
    if x2exit:
        # no neighbour in U: solo only for a bad vertex
        M.Add(k==0);M.Add(h==0);M.Add(lx==0);M.Add(x3sW==0);M.Add(ix<=bad);M.Add(N2<=dW)
    else:
        part=M.NewBoolVar('x2partner');M.Add(c2>=1).OnlyEnforceIf(part);M.Add(c2==0).OnlyEnforceIf(part.Not())
        M.Add(N2<=dW-1)
        # solo set of x2: a clique, or (all isolated vertices in N(x2)) or (x3 in N with three adjacent pairs inside N)
        t=[M.NewBoolVar(f'cl{i}') for i in range(5)]+[M.NewBoolVar('allI'),M.NewBoolVar('p3'),M.NewBoolVar('b3')];M.AddBoolOr(t)
        M.Add(c2<=1).OnlyEnforceIf(t[0])
        M.Add(k==1).OnlyEnforceIf(t[1]);M.Add(c2==2).OnlyEnforceIf(t[1])
        M.Add(lx==1).OnlyEnforceIf(t[2]);M.AddImplication(t[2],x3sW);M.Add(c2==2).OnlyEnforceIf(t[2])
        M.AddBoolAnd([t[3].Not(),t[4].Not()])
        M.Add(I==ix+jx).OnlyEnforceIf(t[5]);M.Add(N2==5).OnlyEnforceIf(t[5])
        M.AddImplication(t[7],bad);M.Add(N2==5).OnlyEnforceIf(t[7]);M.Add(k==2).OnlyEnforceIf(t[7])
        inN=M.NewBoolVar('');M.AddBoolOr([x3sW,xa]).OnlyEnforceIf(inN);M.AddImplication(t[6],inN);M.Add(k+lx>=3).OnlyEnforceIf(t[6])
    # normal vertices of W
    b=V('badpartner',0,1);M.Add(b<=bad)   # partner only of the bad vertex, normal, N<=3
    wP=pr['P','D']+pr['P','P'];w1=2*(pr['D','P']+pr['D','D'])+h+lf['n','s']+lf['n','L']+iso['n','s']+iso['n','N']-b
    M.Add(b<=iso['n','s']+iso['n','N'])
    w0=V('w0');wE=V('wE');bE=M.NewBoolVar('');M.Add(b>=1).OnlyEnforceIf(bE)
    M.Add(wP+w1+w0+wE+b+1==r)
    if not x2exit: M.Add(wE+bE>=1)
    slots=V('sW');M.Add(slots<=w1+2*w0+3*wE+2*b)
    n3ns=V('n3ns',0,dB);M.Add(n3ns==nW).OnlyEnforceIf(x3sW.Not());M.Add(n3ns==0).OnlyEnforceIf(x3sW)
    M.Add(2*(iso['N','s']+iso['N','N'])+n3ns==slots+jx+xa)
    # U: normal
    uP=pr['P','P']+pr['D','P']+pr['X','P']+pr['H','P'];u1R=2*(pr['P','D']+pr['D','D']+pr['X','D']+pr['H','D'])+lf['n','s']+lf['x','s']+lf['n','L']+lf['x','L']+iso['n','s']+iso['x','s']
    # N_W vertices solo in U: grouped in sets of size 1,2,3 ; x3 (if non-solo in W) may join such a group or be shared with a leaf (counted in lf L) or alone
    g1=V('g1');g2=V('g2');g3=V('g3');xj=M.NewBoolVar('x3joins');M.AddImplication(xj,x3sU);M.AddImplication(xj,x3sW.Not())
    M.Add(g1+2*g2+3*g3==iso['N','s']+xj)
    x3al=M.NewBoolVar('x3alone')
    M.Add(x3al+xj+lf['n','L']+lf['x','L']==1).OnlyEnforceIf(x3sU);M.Add(x3al==0).OnlyEnforceIf(x3sU.Not())
    # members of groups of size>=2 are adjacent to every exit of W
    if not x2exit:
        M.Add(2*g2+3*g3<=3)          # a normal exit has at most three neighbours in B
        # x3 solo in U with a normal partner => x3 adjacent to every exit, otherwise exchange x3 into U
        ex3=M.NewBoolVar('');M.Add(2*g2+3*g3+1-xj<=3).OnlyEnforceIf(x3sU)
        M.AddImplication(x3sU,x3sW.Not())      # exit is not x2, so x3 has a neighbour (the exit) and is not solo with x2 ... two W-neighbours or partner=exit
    else:
        M.Add(2*g2+3*g3-xj<=jx+ix);M.Add(xa==1).OnlyEnforceIf(x3sU)
    u0=V('u0');uZ=V('uZ',1)
    M.Add(uP+u1R+g1+g2+g3+x3al+u0+uZ==r)
    sU=V('sU');M.Add(sU<=u1R+2*g1+g2+2*x3al+3*u0+4*uZ)
    nu3=V('nu3',0,dB);M.Add(nu3==nU).OnlyEnforceIf(x3sU.Not());M.Add(nu3==0).OnlyEnforceIf(x3sU)
    M.Add(2*(iso['n','N']+iso['x','N'])+nu3==sU)
    if minr: M.Maximize(r)
    S=cp_model.CpSolver();S.parameters.num_workers=2;S.parameters.max_time_in_seconds=60
    q=S.StatusName(S.Solve(M))
    if q in('OPTIMAL','FEASIBLE') :
        return q,S.Value(r),{v.Name():S.Value(v) for d in (pr,lf,iso) for v in d.values() if S.Value(v)}|{v.Name():S.Value(v) for v in (nW,nU,x3sW,x3sU,bad,jx,xa,b,w0,wE,g1,g2,g3,xj,x3al,u0,uZ) if S.Value(v)}
    return q,

def normalB(rmin,rmax,shape,where,ex,minr=False):
    """B normal, both high vertices in W or C (C=U in a chain W->U, C=T in a star). where=(class of x2, class of x3); ex = tuple of modes of x2,x3: p partner, n non-partner, z in Z, m partner of non-solo-in-W vertices only (x3 in U)"""
    M=cp_model.CpModel();V=lambda n,a=0,b=3000000:M.NewIntVar(a,b,n);r=V('r',rmin,rmax);D={0:6,1:5}
    modes={c:['P','D']+[t+str(g) for g in (0,1) if where[g]==c and ex[g]=='p' for t in 'XH']+(['B'] if where==(c,c) and ex==('p','p') else []) for c in 'WC'}
    pr={(a,b):V(f'pr_{a}_{b}') for a in modes['W'] for b in modes['C']};M.Add(pr['P','P']==0)
    im={c:['n','N']+[f's{g}' for g in (0,1) if where[g]==c and ex[g] in 'pm'] for c in 'WC'}
    iso={(a,b):V(f'is_{a}_{b}') for a in im['W'] for b in im['C']};M.Add(iso['N','N']==0)
    I=sum(iso.values());M.Add(2*r+1==I+2*sum(pr.values()))
    N={};hiS={}
    for g in (0,1):
        c=where[g];pick=(lambda d,m:sum(v for q,v in d.items() if q['WC'.index(c)]==m))
        k=pick(pr,f'X{g}') if ex[g]=='p' else 0;h=(pick(pr,f'H{g}')+(pick(pr,'B') if 'B' in modes[c] else 0)) if ex[g]=='p' else 0
        s=pick(iso,f's{g}') if ex[g] in 'pm' else 0;j=V(f'j{g}');hiS[g]=j;cS=2*k+h+s;n=cS+j
        if ex[g]=='p':
            M.Add(cS>=1);one1=M.NewBoolVar('');M.Add(n<=D[g]-1).OnlyEnforceIf(one1.Not());M.Add(n<=D[g]);M.Add(cS<=1).OnlyEnforceIf(one1)
            if not(shape=='chain' and c=='C'): M.Add(one1==0)
            a=[M.NewBoolVar('') for _ in range(3)];M.AddBoolOr(a)
            M.Add(cS<=1).OnlyEnforceIf(a[0]);M.Add(k==1).OnlyEnforceIf(a[1]);M.Add(cS==2).OnlyEnforceIf(a[1])
            if g==0: M.Add(I==s+j).OnlyEnforceIf(a[2]);M.Add(n==5).OnlyEnforceIf(a[2])
            else: M.Add(a[2]==0)
        elif ex[g]=='m':
            M.Add(s>=2);M.Add(n<=D[g]);M.Add(s==iso['N',f's{g}'])
        else: M.Add(n<=D[g]+(ex[g]=='z'))
    for c in 'WC':
        i='WC'.index(c);pick=lambda d,m:sum(v for q,v in d.items() if q[i]==m)
        P=pick(pr,'P');one=2*pick(pr,'D')+sum(pick(pr,f'H{g}') for g in (0,1) if f'H{g}' in modes[c])+pick(iso,'n')
        q0=V('q0'+c);q1=V('q1'+c);sl=V('sl'+c)     # q0: exit/Z normal, q1: other non-partners
        hc=[g for g in (0,1) if where[g]==c];M.Add(P+one+q0+q1+len(hc)==r)
        zcap=3 if (shape=='chain' and c=='W') else 4
        # in a chain, U-partners of vertices non-solo in W may lack a W-neighbour (|N|<=3): one extra slot each
        extra=iso['N','n'] if (shape=='chain' and c=='C') else 0
        M.Add(sl<=one+extra+3*q1+zcap*q0);M.Add(2*pick(iso,'N')==sl+sum(hiS[g] for g in hc))
        if shape=='chain' and c=='W': M.Add(q0+sum(ex[g]=='n' for g in hc)>=1)
        else: M.Add(q0+sum(ex[g]=='z' for g in hc)>=1)
    if minr: M.Maximize(r)
    S=cp_model.CpSolver();S.parameters.num_workers=2;S.parameters.max_time_in_seconds=60;q=S.StatusName(S.Solve(M))
    return (q,S.Value(r),{v.Name():S.Value(v) for d in (pr,iso) for v in d.values() if S.Value(v)}) if q in('OPTIMAL','FEASIBLE') else (q,)
if __name__=="__main__":
    for role in ('A1','A2'):
        for ex in (False,True): print('chain, one high in W, one in B',role,'high exit' if ex else 'normal exit',solve(1,1000000,ex,True,role)[:2],'r>=4:',solve(4,1000000,ex,False,role))
    for shape,wh in (('chain',('W','C')),('chain',('C','W')),('chain',('W','W')),('chain',('C','C')),('star',('W','C')),('star',('W','W'))):
        out={}
        for e in itertools.product('pnzm',repeat=2):
            bad=False
            for g in (0,1):
                if e[g]=='z' and shape=='chain' and wh[g]=='W': bad=True
                if e[g]=='m' and not(shape=='chain' and wh[g]=='C'): bad=True
            if bad: continue
            out[e]=normalB(4,1000000,shape,wh,e)[0]
            if out[e]!='INFEASIBLE': print('   ',shape,wh,e,normalB(4,1000000,shape,wh,e,True))
        print('B normal',shape,wh,'r>=4:',set(out.values()),len(out),'modes')

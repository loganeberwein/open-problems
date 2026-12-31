import ta10,a2full
from ortools.sat.python import cp_model as cp
t=('WV','BWBV',((2,4),),{2:3,4:0},2)
print('ta10 on the remaining structure:',ta10.job(t)[1],'(2/4 feasible, 3 infeasible); chain, status',ta10.status((2,4),t[2],t[3],2))
s=open('ta10.py').read()
a="M.Add(ns+sum(oh)+bo>=1)"; assert s.count(a)==1
fix="jj=N(4);jb=M.NewBoolVar('');M.Add(jj>=1).OnlyEnforceIf(jb);M.Add(jj<=bc);M.Add(bo>=1).OnlyEnforceIf(jb);(M.Add(4*(two-jj+1)<=3*(sum(badcar[c])+sum(gm[c])-jj)).OnlyEnforceIf(jb) if tb else None);M.Add(ns+sum(oh)+jb>=1)"
ns={'__name__':'x'};exec(compile(s.replace(a,fix),'ta10fix','exec'),ns);ns['CAP']=1000;print('ta10 + referee line for the all-bad outlet:',ns['job'](t)[1])
print('a2full, 5<=r<=1000:',a2full.Case(t[0],t[1],t[2],(3,0),2).solve(cap=1000,rmin=5)[0],' r>=2 max:',a2full.Case(t[0],t[1],t[2],(3,0),2).solve()[0])
open('ta10fix.py','w').write(s.replace(a,fix))
# decode ta10's solution
loc=dict(zip((2,3,4,5),t[1]));src=s.replace("    return M,r\nTL","    M._i=dict(car=car,badcar=badcar,gm=gm,info=info,slots=slots,K=K);return M,r\nTL").replace("info[c]=[P,one1,ns,","INF[c]=dict(P=P,one1=one1,ns=ns,two=two,mg=mg,bo=bo);info[c]=[P,one1,ns,").replace("    info={}\n","    info={};INF={};M._inf=INF\n")
n2={'__name__':'x'};exec(compile(src,'d','exec'),n2);M,r=n2['model'](loc,'WV',t[2],t[3],2,False,ta10.status((2,4),t[2],t[3],2),cap=1000);M.Add(r>=5);S=cp.CpSolver();S.Solve(M)
f=lambda e:e if isinstance(e,int) else S.Value(e)
print('r',S.Value(r),{c:{k:f(v) for k,v in M._inf[c].items()}|{'solos':sum(f(v) for v in M._i['car'][c]),'bad':sum(f(v) for v in M._i['badcar'][c]),'gm':sum(f(v) for v in M._i['gm'][c])} for c in 'VW'})

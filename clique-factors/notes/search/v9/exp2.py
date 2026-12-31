import certall,fixb,exp,facts,cert,ext,subprocess,time,sys
def meas(N,lim=300,tag='y'):
    f='/tmp/c8/'+tag;ext.cnf(N,N.cl,f+'.cnf');t=time.time();rc=subprocess.run([cert.CAD,'-q','--unsat','--lrat','--no-binary','-t',str(lim),f+'.cnf',f+'.lrat'],capture_output=True).returncode
    if rc!=20: return rc,round(time.time()-t,1)
    v=list(map(int,ext.sh('./lrattrim',f+'.cnf',f+'.lrat')[0].split()));return dict(t=round(time.time()-t,1),cl=len(N.cl),core=v[2],steps=v[3],hints=v[4])
if __name__=="__main__":
    S=[s for s in certall.specs('a2struct')]
    for r in (5,6,7,8):
        for s in [x for x in S if x[1]==r][::40][:4]:
            for k,f in ((4,0),(3,1)): print(s,k,f,meas(fixb.build(*s[1:6],k,s[7],f)),flush=True)
    for hp in ((1,1,1,1),(1,0,0,0),(1,0,2,3),(1,2,2,2)): print(hp,exp.go(4,1,hp,4,'S9',extra=lambda N:setattr(N,'cl',N.cl+facts.facts1(N))),flush=True)

# For E_m: y^2=x(x+1)(x+m^2): conductor N, minimal discriminant, modular degree.
# Split log(deg) into the part from primes l that divide some v_p(Delta_min) (level-lowering candidates) vs the rest.
import cypari2, math, sys
from multiprocessing import Pool
pari=None
def init():
    global pari
    pari=cypari2.Pari(); pari.allocatemem(1500*10**6)
def run(m):
  try:
      E=pari.ellminimalmodel(pari.ellinit([0,1+m*m,0,m*m,0]))
      gr=pari.ellglobalred(E); N=int(gr[0])
      if N>NMAX: return None
      D=abs(int(E[11])); deg=int(pari.ellmoddegree(E))
      fa=pari.factor(D); vps={int(fa[0][i]):int(fa[1][i]) for i in range(len(fa[0]))}
      # level-lowering candidate primes: l | v_p(Delta) for some multiplicative p (v_p(N)=1)
      LL=set()
      for p,v in vps.items():
          if int(pari.valuation(N,p))==1:
              for l in pari.factor(v)[0]: LL.add(int(l))
      fd=pari.factor(deg); ll_part=1
      for i in range(len(fd[0])):
          l=int(fd[0][i]); e=int(fd[1][i])
          if l in LL: ll_part*=l**e
      return (m,N,math.log(D)/math.log(N),math.log(deg)/math.log(N),deg,ll_part,math.log(ll_part)/math.log(deg) if deg>1 else 0)

  except Exception as e:
    return ('ERR',m,str(e)[:80])
NMAX=int(sys.argv[2])
if __name__=="__main__":
    import json
    out=open("cong_inc.jsonl","w")
    with Pool(2,initializer=init) as P:
        for r in P.imap_unordered(run, range(2,int(sys.argv[1])), chunksize=4):
            if r and r[0]!='ERR': out.write(json.dumps(r)+"\n"); out.flush()

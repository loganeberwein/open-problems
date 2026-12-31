"""Clean lemma with h high classes: M={U}+h classes, gap b=t+h-s, s=1..h-1; class i of r vertices; |T|=t-1+h=b+s-1.
types: solo (s0,N), 1<=s0<=N<=b ; non-solo N=2b-g, g>=-s, at most s+g edges to T+U.
Program A: is there a class in which no y has exactly two neighbours z1,z2, both non-solo, one of them with g<0, the other with g<=b-2 ?
Program B: the double count with l classes of T lost, for the given pair."""
import itertools,sys
from ortools.sat.python import cp_model
def solve(M):
    S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=60;return S.StatusName(S.Solve(M))
def A(b,s):
    M=cp_model.CpModel();V=lambda n,a=0,c=10**6:M.NewIntVar(a,c,n);r=V('r',2,10**4)
    ty={('S',k,N):(k,N) for N in range(1,b+1) for k in range(1,N+1)}|{('N',0,N):(0,N) for N in range(0,2*b+s+1)}
    c={t:V(str(t),0,10**4) for t in ty};M.Add(sum(c.values())==r);T=list(ty);g=lambda t:2*b-t[2]
    ok=lambda t,u:t[0]=='N'==u[0] and min(g(t),g(u))<0 and max(g(t),g(u))<=b-2
    p={(t,u):V(f'p{t}{u}') for i,t in enumerate(T) for u in T[i:] if not ok(t,u)};e={t:V(f'e{t}') for t in T};nt=V('nt');M.Add(sum(e.values())>=3*nt)
    for t in T: M.Add(sum(v*(2 if k==(t,t) else 1) for k,v in p.items() if t in k)+e[t]==(ty[t][1]-ty[t][0])*c[t])
    M.Add(sum(ty[t][0]*c[t] for t in T)+sum(p.values())+nt==b*r+1);return solve(M)
def B(b,s,g1,g2,l):
    M=cp_model.CpModel();V=lambda n,a=0,c=10**6:M.NewIntVar(a,c,n);r=V('r',2,10**4);t1=b+s-1-l
    ty={('S',k,N):(k,N) for N in range(1,b+1) for k in range(1,N+1)}|{('N',0,N):(0,N) for N in range(0,2*b+s+1)}
    c={t:V(str(t),0,10**4) for t in ty};M.Add(sum(c.values())==r)
    M.Add(sum((k+N)*c[t] for t,(k,N) in ty.items())>=2*(b*r+1))
    for g in {g1,g2}: M.Add(c['N',0,2*b-g]>=(g1==g)+(g2==g))
    ed=sum(((t1+b-t[2]) if t[0]=='S' else (s+2*b-t[2]))*c[t] for t in ty)-(s+g1)-(s+g2)
    M.Add(ed>=t1*r-(b-2+t1));return solve(M)
if __name__=="__main__":
    for h in (2,3,4,5):
        for s in range(1,h):
            bs=range(max(2,1+h-s),8);a={A(b,s) for b in bs};res={}
            for b in bs:
                for g1 in range(-s,0):
                    for g2 in range(g1,b-1):
                        # classes lost: worst case of the text: max(1, s+g2-1, min(s+g1,s+g2)) , at most b-1
                        for l in range(0,min(b-1,max(1 if s+g1>0 else 0,s+g2-1,min(s+g1,s+g2)))+1): res.setdefault(B(b,s,g1,g2,l),[]).append((b,g1,g2,l))
            print(f"h={h} s={s}: existence of the pair fails in: {a}; double count:",{k:(len(v),v[:4]) for k,v in res.items()},flush=True)

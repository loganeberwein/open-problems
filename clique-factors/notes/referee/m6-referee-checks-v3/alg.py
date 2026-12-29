import itertools as it,subprocess
from fractions import Fraction as F
def dec(l):
    n=ord(l[0])-63;b=[(ord(c)-63)>>k&1 for c in l[1:].strip() for k in range(5,-1,-1)];d=[0]*n;k=0
    for j in range(1,n):
        for i in range(j): d[i]+=b[k];d[j]+=b[k];k+=1
    return d
for n in range(2,9):              # n=m-2 partners
    m=n+2;tot=bad1=bad2=fail=0;worst=None;md=set()
    for l in subprocess.run(['/home/claude/chk/geng','-q',str(n)],capture_output=True,text=True).stdout.split():
        d=dec(l);tot+=1; free=sorted([2+x for x in d]+[m-1]); nofin=any(f<i+1 for i,f in enumerate(free))
        cond=any(sum(x<=k-3 for x in d)>=k for k in range(3,m-1)); bad1+=nofin!=cond
        if nofin: fail+=1; out=n*(m-3)-sum(d); worst=out if worst is None else min(worst,out); bad2+=out<2*n; md.add(max(d))
    print(f"m={m}: graphs {tot}, Lemma K does not finish {fail}, 1.3 condition mismatches {bad1}, min outgoing edges {worst} (2(m-2)={2*n}), max degrees possible {sorted(md)}")
for m in range(5,41):
    D={i:max(m,2*m-1-i) for i in range(2,m+1)}; w=2*m-4
    def best(tight):
        # contributions are additive: x in X0 gives 2, x in A gives max over s
        tot=F(-2)-(1 if tight else 0)      # tight: each class has an outlet outside P, U (or a high one with s=0)
        for i,d in D.items():
            c=[F(d-2,w)+(F(m-2,1)*0)]+[F((d-1 if tight else d)+s-2,w)+s for s in range(1,d-m+3)]
            if tight: c[0]+=F(2,w)
            tot+=max(2,max(c))
        return tot
    f=F(m*m-m+2,2)*F(2*m-3,2*m-4)+F(3*m-5,4)-2
    assert best(0)==f,(m,best(0),f)
    if m<9: print(m,"1.5 bound",float(f),"-> r <=",int(f)," with outlets and d_H=D-1:",int(best(1)))
print("1.5 algebra agrees with direct maximisation for m=5..40")

from math import isqrt
from sympy import factorint, primefactors, jacobi_symbol
J1={0:1,1:2,2:3,3:5,4:7,5:11,6:13,7:17,8:20,9:23,10:29}
def cf_Q(n):
    a0=isqrt(n); P,Q=0,1; out=[]
    while True:
        a=(a0+P)//Q; P=a*Q-P; Q=(n-P*P)//Q; out.append(Q)
        if Q==1: return out
def split_primes(n):
    return [p for p in primefactors(1) ]
def info(n):
    c=len([p for p in primefactors(n) if p>2]); B=isqrt(n)/(2*J1[c])
    Qs=cf_Q(n)
    hits=[(Q,p) for Q in Qs for p in primefactors(Q) if p>2 and n%p]
    good=[(Q,p) for Q,p in hits if Q<=B]
    ls=next(p for p in range(3,10**6,2) if all(p%d for d in range(3,int(p**.5)+1,2)) and n%p and jacobi_symbol(n%p,p)==1)
    m=isqrt(n); rd=any(r!=0 and (4*m)%abs(r)==0 for r in (n-m*m, n-(m+1)**2))
    return dict(n=n,B=round(B,1),period=len(Qs),minQsplit=min([Q for Q,_ in hits],default=None),crit=bool(good),least_split=ls,RD=rd)
good=[3,4,6,8,12,14,18,20,24,30,32,38,42,48,54,60,62,68,72,80,84,90,98,108,110,132,138,140,150,180,182,198,252,318,360,398,468,570,572,930,1722]
near=[int(l.split()[0]) for l in open('ng.txt') if l.split()[1]=='1']
for name,L in (('good',[g for g in good if g>4 and isqrt(g)**2!=g]),('near',near)):
    rows=[info(n) for n in L]
    print(name,len(rows),'crit holds:',sum(r['crit'] for r in rows),' RD type:',sum(r['RD'] for r in rows),
          ' max least_split/sqrt n:',max(r['least_split']/r['n']**.5 for r in rows))
    for r in rows[-6:]: print('  ',r)
# control: random even n with n-1 prime in [1e6,1.2e6]
from sympy import isprime
ctl=[n for n in range(1000000,1200000,2) if isprime(n-1) and isqrt(n)**2!=n]
rows=[info(n) for n in ctl]
print('control',len(rows),'crit holds',sum(r['crit'] for r in rows),'RD',sum(r['RD'] for r in rows),
      'crit fails & not RD', sum((not r['crit']) and not r['RD'] for r in rows))

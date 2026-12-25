import itertools, subprocess, random
from sympy import primerange
def brute(L, ps):
    best=0
    for rs in itertools.product(*[range(min(p,L)) for p in ps]):
        cov=set()
        for p,r in zip(ps,rs): cov.update(range(r,L,p))
        best=max(best,len(cov))
    return best
random.seed(1); bad=0; n=0
cases=[(13,[3,5,7,11]),(17,[3,5,7,11,13]),(20,[3,5,7,11,13,17]),(23,[3,5,7,11,13,17,19]),(11,[3,5,7]),(29,[3,5,7,11,13,17,19]),(16,[5,7,11,13]),(21,[3,7,11,13,17])]
for L,ps in cases:
    a=brute(L,ps); b=int(subprocess.check_output(["./maxcov",str(L)]+[str(p) for p in ps])); n+=1
    print(L,ps,a,b,"OK" if a==b else "MISMATCH")

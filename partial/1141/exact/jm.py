import itertools, functools, subprocess
from sympy import primerange
@functools.lru_cache(None)
def maxcov(L, primes):
    return int(subprocess.check_output(["./maxcov", str(L)] + [str(p) for p in primes]))
def ok(L, c, m):
    small=list(primerange(3,L)); s=min(c,len(small))
    return all(maxcov(L,T)+(c-s) <= L-m for T in itertools.combinations(small,s))
def J(c,m):
    L=m
    while not ok(L,c,m): L+=1
    return L
if __name__=="__main__":
    for c in range(0,14):
        print(c, J(c,1), J(c,2), flush=True)

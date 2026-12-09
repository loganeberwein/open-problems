# rad(X_a)=rad(X_b) test without factoring: rad(A) subset rad(B) iff stripping gcds with B reduces A to 1.
import cypari2, math
pari=cypari2.Pari()
def sub(A,B):
    while True:
        g=math.gcd(A,B)
        if g==1: return A==1
        while A%g==0: A//=g
def fund(d):
    u=pari.quadunit(4*d)
    if int(pari.norm(u))==-1: u=u*u
    return int(pari.trace(u))//2
ds=[d for d in range(2,400) if int(pari.issquarefree(d))]
same=[]; checked=0
for d in ds:
    t=fund(d); X=[1,t]
    for n in range(2,61): X.append(2*t*X[-1]-X[-2])
    for a in range(1,61):
        for b in range(a+1,61):
            checked+=1
            if sub(X[a],X[b]) and sub(X[b],X[a]): same.append((d,a,b,X[a],X[b]))
print(f"{len(ds)} squarefree d < 400, indices 1..60: {checked} pairs checked, same radical: {len(same)}")
for s in same[:10]: print("  ",s[:3])

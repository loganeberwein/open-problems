# AffModels.lean from measure.txt: the corner and the side model of the measure for k >= 10
import sys
L=[l.split() for l in open(sys.argv[1])];W,R,Hh=map(int,L[0]);l0,l1,l2,al,bn,bf=[list(map(int,l)) for l in L[1:7]];m=int(L[7][0])
cl={(int(a),int(b)):int(c) for a,b,c in (l for l in L[8:8+m])};Hs={(int(a),int(b)):int(c) for a,b,c in (l for l in L[9+m:] if l)}
assert not any(l1) and not any(l2) and W==10000 and R==4 and Hh==12
pk=lambda v:'0x%x'%sum(x<<(16*i) for i,x in enumerate(v))
print('def clT : ℕ := '+pk([cl.get((i,j),0) for i in range(16) for j in range(16)]))
print('def hsT : ℕ := '+pk([Hs.get((i,j),0) for j in range(16) for i in range(16)]))
for n,v in (('laT',l0),('alT',al),('bnT',bn),('bfT',bf)):print(f'def {n} : ℕ := {pk(v)}')

import json,sys
d=json.load(open(sys.argv[1]));q=d['q'];n=q*d['k'];sh=2*q;N=n+2*sh;print(d['W'],N)
for T in(d['V'],d['H']):
    L=[(p+sh,[0]*sh+r+[0]*sh) for p,r in enumerate(T) if any(r)];print(len(L));[print(p,*r) for p,r in L]
for j in range(N):print(*([0]*N if j<sh or j>=sh+n else [0]*sh+d['cell'][j-sh]+[0]*sh))

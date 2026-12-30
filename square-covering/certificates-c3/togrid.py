# measure -> grid file for gridcheck.  corner: local world [0,6]^2 (true for k>=10); finite: [0,k]^2.  shift +2
import json,sys
d=json.load(open(sys.argv[1]));W=d['W']
if 'lam' in d:
    n=24;P=4*d['R'];cell=[[0]*n for _ in range(n)];H=[[0]*n for _ in range(n+1)];V=[[0]*n for _ in range(n+1)]  # H[j][i], V[i][j], cell[j][i]
    for i in range(16):
        for j in range(16): cell[j][i]=d['cell'][i][j]
    for i,j,w in d['H']:H[j][i]=w
    for i,j,w in d['V']:V[i][j]=w
    al=d['al']+[W]*12;lam=d['lam']+[0]*12
    prof=lambda tab,j,i:(tab[j] if i%4 in(0,3) else 0) if tab is d['bn'] else (tab[j] if i%4 in(1,2) else 0)
    for i in range(n):
        for j in range(n):
            if i>=P or j>=P:
                m=min(i,j);cell[j][i]=al[m]
    for i in range(P,n):
        for j in range(12):
            w=prof(d['bn'],j,i)+prof(d['bf'],j,i);H[j][i]=w;V[j][i]=w
    for x in range(P,n+1,4):
        for j in range(12):V[x][j]=lam[j];H[x][j]=lam[j]
else:
    n=4*d['k'];cell=d['cell'];H=d['H'];V=d['V']
N=n+16;print(W,N);
for T in(V,H):
    L=[(p+8,[0]*8+r+[0]*8) for p,r in enumerate(T) if any(r)];print(len(L));[print(p,*r) for p,r in L]
for j in range(N):print(*([0]*N if j<8 or j>=8+n else [0]*8+cell[j-8]+[0]*8))

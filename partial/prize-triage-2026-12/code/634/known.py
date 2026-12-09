# Sound known-tileable families (no unjustified product closure):
# a^2+b^2 (incl squares, 2a^2), 3a^2, 6a^2 (Soifer), plus sporadic 143,312 (Beeson-Rosu, from text), 330, 4830
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 200
S=set()
for a in range(0,N):
  for b in range(a,N):
    v=a*a+b*b
    if 0<v<=N:S.add(v)
for a in range(1,N):
  for c in (3,6):
    if c*a*a<=N:S.add(c*a*a)
S|={x for x in (143,312,330,4830) if x<=N}
prime=lambda p:p>1 and all(p%d for d in range(2,int(p**.5)+1))
ruled=[n for n in range(1,N+1) if n not in S and prime(n) and n%4==3 and n>3]
open_=[n for n in range(1,N+1) if n not in S and n not in ruled]
print("tileable-known count<=%d:"%N,len(S))
print("open composite:",open_)

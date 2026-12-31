import split9, json, sys
from tables import STRONG, entry
k=8; T=STRONG[8]
for r,comps in [(0,(7,3)),(0,(7,5)),(0,(9,3))]:
    m=sum(comps)+3+r; Dmax=entry(T,k,m)-1
    d,st,sec,nc=split9.solve(k,m,r,comps,Dmax=Dmax,workers=2,tl=1200,minimize=False)
    tag='FEASIBLE' if st.startswith(('OPTIMAL','FEASIBLE')) else st.split()[0]
    print(json.dumps(dict(k=k,r=r,comps=comps,m=m,table_m=Dmax+1,result=tag,D=d if tag=='FEASIBLE' else None,seconds=sec,clauses=nc)),flush=True)

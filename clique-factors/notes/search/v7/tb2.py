"""chain, z normal in the upper class, N_B(z)<=3, solo for y1,y2 non-adjacent, both with >=2 neighbours in the lower class (so each is an isolated normal vertex or a high vertex): does the exact exchange always finish?"""
import ta7,itertools
def exists(HB,E,leaf,s):
    for t in ta7.table(HB,E,tuple(leaf[x] for x in HB),s,3):
        S=['n']*t[0]+[x for i,x in enumerate(HB) if t[4+2*i+1]==2]
        if any(not(a!='n' and b!='n' and ((a,b) in E or (b,a) in E)) for a,b in itertools.combinations(S,2)): return t
if __name__=="__main__":
    n=0;bad=[];bb=[]
    for k in range(5):
        for HB in itertools.combinations((2,3,4,5),k):
            for E,leaf in ta7.structures(HB):
                for s in range(ta7.SMAX+1):
                    st=ta7.status(HB,E,leaf,s)
                    if st is None: continue
                    n+=1;t=exists(HB,E,leaf,s)
                    if t: (bb if any(st.values()) else bad).append((HB,E,tuple(leaf.values()),s,t))
    print(n,'structures; no finish possible: all good',len(bad),bad[:8],'| some bad',len(bb),bb[:8])

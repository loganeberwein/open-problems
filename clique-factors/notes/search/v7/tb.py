import ta7,itertools
n=0;bad=[]
for k in range(5):
    for HB in itertools.combinations((2,3,4,5),k):
        for E,leaf in ta7.structures(HB):
            for s in range(ta7.SMAX+1):
                st=ta7.status(HB,E,leaf,s)
                if st is None or any(st.values()): continue
                n+=1
                if ta7.twobad(HB,E,leaf,s,3): bad.append((HB,E,tuple(leaf.values()),s))
print(n,'all-good structures; normal vertex with <=3 neighbours in B solo for two non-adjacent ones without a finish:',len(bad),bad[:10])

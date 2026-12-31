from solo5 import *
for r in (3,4,5,6):
    S=set()
    for n,H,ed in graphs(r,(4,3)):
        adj=[0]*n
        for a,b in ed: adj[a]|=1<<b;adj[b]|=1<<a
        # fast balance test through components
        def ok(y):
            seen={y};im=[]
            for v in range(n):
                if v in seen: continue
                st=[(v,1)];seen.add(v);s=0
                while st:
                    x,c=st.pop();s+=c
                    for w in range(n):
                        if adj[x]>>w&1 and w not in seen: seen.add(w);st.append((w,-c))
                im.append(abs(s))
            R={0}
            for i in im: R={a+b for a in R for b in (i,-i)}
            return 0 in R
        bn=sum(not ok(v) for v in range(n) if v not in H);bh=tuple(int(not ok(h)) for h in H)
        if bn or any(bh): S.add((tuple(bin(adj[h]).count('1') for h in H),bn,bh))
    print(r,sorted(S))

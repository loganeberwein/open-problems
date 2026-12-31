from best import *
class Near(Best):
    """adds statically every type-F certificate whose partition differs from the given state by at most kmax moved vertices, and for a=1 short gain clauses."""
    def flows(self,k):
        p=self.p;arcs=[(i,j) for i in range(p) for j in range(p) if i!=j];out=[]
        for F in itertools.combinations_with_replacement(arcs,k):
            net=[0]*p
            for i,j in F: net[i]-=1;net[j]+=1
            net[0]+=1                       # X_0 loses one
            pos=[i for i in range(p) if net[i]>0]
            if all(x>=0 for x in net) and sum(net)==1: out.append((F,pos[0]))
        return out
    def near(self,kmax):
        C=self.C;var=self.var;z=self.z;res=[];seen=set()
        for k in range(1,kmax+1):
            for F,cv in self.flows(k):
                if cv not in self.A: continue
                cnt={}
                for f in F: cnt[f]=cnt.get(f,0)+1
                frm={}
                arcs=list(cnt)
                def rec(i,used,mv):
                    if i==len(arcs): yield mv;return
                    (a,b)=arcs[i]
                    for T in itertools.combinations([x for x in C[a] if x not in used],cnt[arcs[i]]):
                        yield from rec(i+1,used|set(T),mv+[(x,b) for x in T])
                for mv in rec(0,frozenset(),[]):
                    M=dict(mv)
                    for v in C[cv]:
                        if v in M: continue
                        K=[[x for x in c if x not in M and x!=v] for c in C]
                        lits=[-z[v]];
                        for x,b in mv: lits+=[var[x,q] for q in K[b]]
                        for (x,b),(y,d) in itertools.combinations(mv,2):
                            if b==d and self.col[x]!=self.col[y]: lits.append(var[x,y])
                        t=tuple(sorted(lits))
                        if t in seen: continue
                        seen.add(t);P=[K[i]+[x for x,b in mv if b==i] for i in range(self.p)]
                        res.append((list(t),('F',v,[sorted(q) for q in P])))
        return res
    def gains(self):
        """a=1: V'=V-z+y, z not in Z, z into class D of B, or (y in D) into D-y ; y2 misses V' => two accessible classes. Better state: excluded."""
        if self.a!=1: return []
        V=self.C[1];var=self.var;col=self.col;out=[]
        for z in V:
            for y in self.B:
                base=[self.z[z]]+[var[y,w] for w in V if w!=z]
                for d in range(self.p):
                    if d==1: continue
                    # class sizes: X_0 has r+1. after y leaves its class c and z enters d
                    c=col[y];size=[len(x) for x in self.C];size[c]-=1;size[d]+=1
                    if sorted(size)!=[self.r]*(self.p-1)+[self.r+1]: continue
                    e=[var[z,x] for x in self.C[d] if x!=y]
                    for y2 in self.B:
                        if y2==y: continue
                        g=[var[y2,w] for w in V if w!=z]+([var[y2,y]] if (y2,y) in var else [])
                        out.append(base+e+g)
        return out
    def prepare(self,k=3):
        N=self.near(k);self.static=N;self.cl=self.cl+[c for c,_ in N];G=self.gains();self.cl+=G;return len(N),len(G)
if __name__=="__main__":
    for a,hp in ((1,(2,2,2,3)),(2,(0,3,1,1)),(3,(1,3,2,2)),(1,(2,0,0,2)),(3,(3,1,2,3)),(1,(2,3,2,3)),(1,(1,1,1,1)),(2,(1,2,1,2))):
        c=Near(4,5,a,hp,(6,5,4,4));t=time.time();k=c.prepare(int(sys.argv[1]));print(a,hp,k,round(time.time()-t,1),c.run(50),flush=True)

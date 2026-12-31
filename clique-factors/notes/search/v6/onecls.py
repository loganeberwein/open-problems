"""Placement a=1, both high vertices in the accessible class V, r=3 (V={x2,x3,u}). B is normal, b=m-2 classes.
Two extra clause families, valid in every counterexample; they use only Hajnal-Szemeredi and `oneHigh` (both in Lean):
F1: v in Z cap V is the only neighbour in V of no y in B.  (V-v+y, and B-y is equitable by HS: H-v is coloured.)
F2: v in Z, w,t the other two vertices of V, y1,y2 in B non-adjacent and both not adjacent to t (so both are adjacent to w, by F1).
    V-v-w+y1+y2 and B-y1-y2+w. In B-y1-y2+w the vertex w has degree <= 2b-2 if N(w)<=2b, i.e. always except w=x2 in Z, and every other vertex has degree <= b-1
    unless some q has w as its only neighbour in V, e(q)=b-1, q not adjacent to y1,y2. So such a q exists (otherwise H-v is coloured)."""
from cube import *
class One(Case):
    def __init__(self,r,m,bd,F2=True):
        super().__init__(r,m,1,(1,1),bd);self.bd=bd;b=m-2;V=self.C[1];B=sorted(self.B);var,z,cl=self.var,self.z,self.cl
        self.full={}
        for q in B:                      # full[q] => e(q) >= b-1
            f=self.new();E=[var[q,x] for x in B if self.col[x]!=self.col[q]];atleast(E,b-1,self.new,cl,f);self.full[q]=f
        for v in V:
            for y in B: cl.append([-z[v],-var[v,y]]+[var[w,y] for w in V if w!=v])
        if not F2: return
        for w in V:
            for y1,y2 in itertools.combinations(B,2):
                e12=[var[y1,y2]] if (y1,y2) in var else [];qs=[]
                for q in B:
                    if q in (y1,y2): continue
                    a=self.new();qs.append(a);cl+=[[-a,var[q,w]],[-a,self.full[q]]]+[[-a,-var[q,t]] for t in V if t!=w]+[[-a,-var[q,y]] for y in (y1,y2) if (q,y) in var]
                for v in V:
                    if v==w: continue
                    t=[x for x in V if x not in (v,w)][0]
                    cl.append([-z[v],var[y1,t],var[y2,t]]+e12+qs+([z[w]] if w==self.H[0] else []))
def workO(j):
    r,m,bd,lab,L,lim,images,F2=j;c=One(r,m,bd,F2);t0=time.time()
    R=c.run(1e9 if len(lab)>=len(c.D) else lim,seed=1,images=images,assume=L)
    return j,(R[0],)+tuple(R[1:4]),(split(c,lab,L,len(lab)) if R[0]=='TIMEOUT' else []),round(time.time()-t0,1)
if __name__=="__main__":
    r,m=3,int(sys.argv[1]);lim=float(sys.argv[2]);bd=eval(sys.argv[3]) if len(sys.argv)>3 else (2*m-4,2*m-5)
    c=One(r,m,bd);todo=[(r,m,bd,lab,L,lim,60,True) for lab,L in split(c,(),[],0)];T=time.time();tot=0
    with Pool(2) as P:
        while todo:
            nxt=[];K={};print('level',len(todo[0][3]),'subcases',len(todo),flush=True)
            for i,(j,R,sub,t) in enumerate(P.imap_unordered(workO,todo)):
                K[R[0]]=K.get(R[0],0)+1;tot+=t
                if R[0]=='COUNTEREXAMPLE': print(R);sys.exit()
                nxt+=[(r,m,bd,lab,L,lim,60,True) for lab,L in sub]
                if i%200==199 or t>60: print('  ',i+1,K,len(nxt),f'{time.time()-T:.0f}s',flush=True)
            print('  done',K,f'{time.time()-T:.0f}s',flush=True);todo=nxt
        print(f'RESULT r={r} m={m} a=1 (1,1): all subcases UNSAT, cpu {tot:.0f}s, wall {time.time()-T:.0f}s')

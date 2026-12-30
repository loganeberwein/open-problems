from cd3x import *
def val(P,nc,ac,w,ex):
    try:c=certify(P,nc,ac,w,ex)
    except Exception as e:return None
    if c[0]=='gap':return c[1] if c[1]<8.9 else None
    if c[0]=='NONREAL':return -50.
    return None
def main(seed,BUD,rank=3):
    rd=random.Random(seed);T0=time.time();best=[];n=ev_=0;hist=[]
    while time.time()-T0<BUD:
        p=rd.choice([2,2,3,3,5]);V=pts(p);k=rd.randint(4,min(7,len(V)-1));E=rd.sample(V,k+1);P=polys(p,E[0],E[1:])
        if len(P[2])==0:continue
        m=rd.choice([1,2,3,5]);nc=[rd.randint(1,4)+m for _ in range(k)];ac=[rd.randint(0,2) for _ in range(k)];ex=[(m,rd.randint(1,3))]
        w=[float('%.3g'%np.exp(rd.gauss(0,2))) for _ in range(k)];g=val(P,nc,ac,w,ex);n+=1
        if g is None:continue
        for it in range(250):
            n2,a2,x2,w2=list(nc),list(ac),list(ex),list(w);r=rd.random()
            if r<.65:
                i=rd.randrange(k);w2[i]=float('%.3g'%(w2[i]*np.exp(rd.gauss(0,rd.choice([.1,.5,2])))))
                if rd.random()<.3:f=np.exp(rd.gauss(0,.7));w2=[float('%.3g'%(v*f)) for v in w2]
                w2=[min(max(v,1e-5),1e5) for v in w2]
            elif r<.8:i=rd.randrange(k);n2[i]=max(1,min(60,n2[i]+rd.choice([-3,-1,1,3,10])))
            elif r<.95:i=rd.randrange(k);a2[i]=max(0,min(12,a2[i]+rd.choice([-1,1,2])))
            else:x2=[(rd.randint(1,7),rd.randint(0,6))]
            h=val(P,n2,a2,w2,x2);ev_+=1
            if h is not None and h<=g:g,nc,ac,w,ex=h,n2,a2,w2,x2
            if g<0:print('VIOLATION',g,p,E,nc,ac,w,ex,flush=True);return
            if time.time()-T0>BUD:break
        hist.append((g,p,E,nc,ac,w,ex))
    hist.sort(key=lambda t:t[0]);print('seed',seed,'climbs',n,'evaluations',ev_,'smallest log-gaps',[('%.2e'%h[0]) for h in hist[:6]]);print(hist[0])
if __name__=="__main__":main(int(sys.argv[1]),float(sys.argv[2]))

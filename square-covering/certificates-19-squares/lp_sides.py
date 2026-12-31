# LP for one side distribution (l,b,r,t) and inside count, 4 corners: maximize mass - sum n_X p_X ; highspy persistent.  argv q use l,b,r,t inside tl tag
import numpy as np,ctypes,sys,time,pickle,highspy
q=int(sys.argv[1]);use=sys.argv[2];CL=eval(sys.argv[3]);TL=float(sys.argv[5]);tag=sys.argv[6];sd=tuple(eval(sys.argv[4]))
k0=4;n=k0*q;hq=1/q;L=2*n
# symmetry group elements fixing sd. maps on (a,b) in half units: g=(r rotations, m mirror)
def act(r,m,a,b):
    if m:a=L-a
    for _ in range(r):a,b=L-b,a
    return a,b
def side_of(a,b):return {(0,n):0,(n,0):1,(L,n):2,(n,L):3}[(a,b)]
pts=[(0,n),(n,0),(L,n),(n,L)];Gs=[]
for r in range(4):
    for m in(0,1):
        pm=[side_of(*act(r,m,*p)) for p in pts]
        if all(sd[pm[i]]==sd[i] for i in range(4)):Gs.append((r,m))
print('stabilizer',len(Gs))
var={};mult=[]
def reg(kind,shape,mid,meas):
    ids=-np.ones(shape,int)
    for i in range(shape[0]):
        for j in range(shape[1]):
            a,b=mid(i,j)
            if (kind in(1,2) and 's' not in use)or(kind==3 and 'p' not in use)or(kind==0 and 'c' not in use):continue
            c=min(((kind if (kind in(0,3) or r%2==0) else 3-kind),)+act(r,m,a,b) for r,m in Gs)
            if c not in var:var[c]=len(mult);mult.append(0.)
            ids[i,j]=var[c];mult[var[c]]+=meas
    return ids.ravel()
ids=[reg(0,(n,n),lambda i,j:(2*i+1,2*j+1),hq*hq),reg(1,(n,n+1),lambda i,j:(2*i+1,2*j),hq),reg(2,(n+1,n),lambda i,j:(2*i,2*j+1),hq),reg(3,(n+1,n+1),lambda i,j:(2*i,2*j),1.)]
K=len(mult);mult=np.array(mult);D_=ctypes.c_double
lib=ctypes.CDLL('./bande.so');P=ctypes.POINTER(D_);PI=ctypes.POINTER(ctypes.c_int);f=lambda z:z.ctypes.data_as(P)
lib.row.argtypes=[D_]*3+[PI,PI,P];lib.search.argtypes=[D_,ctypes.c_int,ctypes.c_int,P,D_,ctypes.c_uint,ctypes.c_int,P];lib.prices.argtypes=[P,D_];lib.klass.argtypes=[D_]*3
W=[np.zeros(len(x)) for x in ids];lib.setup.argtypes=[ctypes.c_int]*2+[P]*4;lib.setup(n,q,*[f(w) for w in W]);pp=np.ones(32);lib.prices(f(pp),float(k0))
# CL: list of (count, [class ids]); classes 0 corner,1 corner with unit point,2 B,3-6 side,7-10 side with midpoint,11 inside,12 inside with centre
C=len(CL)+1;cnt=np.array([c for c,_ in CL]+[0],float);cmap={z:i for i,(_,l) in enumerate(CL) for z in l}
h=highspy.Highs();h.setOptionValue('output_flag',False);INF=highspy.kHighsInf
for j in range(K):h.addCol(-float(mult[j]),0.,40.,0,[],[])
for j in range(C):h.addCol(float(cnt[j]),.4 if cnt[j] else 0.,1.6 if cnt[j] else 8.,0,[],[])
h.addRow(19.,19.,int((cnt>0).sum()),np.array([K+j for j in range(C) if cnt[j]],np.int32),cnt[cnt>0])
kk=np.zeros(20000,np.int32);ii=np.zeros(20000,np.int32);vv=np.zeros(20000);buf=[]
def add(x,y,t):
    c=lib.row(x,y,t,kk.ctypes.data_as(PI),ii.ctypes.data_as(PI),f(vv));d={}
    for a in range(c):
        v=ids[kk[a]][ii[a]]
        if v>=0:d[v]=d.get(v,0)+vv[a]
    if d:
        z=cmap.get(lib.klass(x,y,t),C-1);d[K+z]=-1.;buf.append((np.fromiter(d.keys(),np.int32),np.fromiter(d.values(),float)))
def feed():
    if not buf:return
    m=len(buf);st=np.cumsum([0]+[len(a) for a,_ in buf])[:-1].astype(np.int32);h.addRows(m,np.full(m,-INF),np.zeros(m),int(sum(len(a) for a,_ in buf)),st,np.concatenate([a for a,_ in buf]),np.concatenate([b for _,b in buf]));buf.clear()
rng=np.random.default_rng(1)
for x in np.arange(-.5,k0+.51,1/(2*q)):
    for y in np.arange(-.5,k0+.51,1/(2*q)):
        for e in(1e-4,-1e-4):
            for e2 in(1e-4,-1e-4):add(x+e,y+e2,1e-6)
out=np.zeros(80000);base=np.concatenate([[1e-4,1e-3,.004,.01,.02,.03,.045,.06,.08],np.linspace(.1,np.pi/4-.02,16)]);t0=time.time()
print('vars',K,flush=True)
for it in range(400):
    feed();t1=time.time()
    for sv_,tlim in(('simplex',60.),('ipm',120.),('simplex',400.)):
        h.setOptionValue('solver',sv_);h.setOptionValue('time_limit',h.getRunTime()+tlim);h.run()
        if h.getModelStatus()==highspy.HighsModelStatus.kOptimal:break
        h.clearSolver()
    yy=np.maximum(np.array(h.getSolution().col_value),0);y=yy[:K];p=yy[K:];V=mult@y;tl=time.time()-t1
    
    for z in range(13):pp[z]=p[cmap[z]] if z in cmap else 8.;lib.prices(f(pp),float(k0))
    for w,i in zip(W,ids):w[:]=np.where(i>=0,y[np.maximum(i,0)],0.)
    ths=base+rng.random(len(base))*np.minimum(base,.03);c=lib.search(k0/2,8 if it<60 else 12,len(ths),f(ths.copy()),1+1e-4,int(rng.integers(1<<30)),1500,f(out));mx=out[0]-1 if c else 0
    if it%4==0 or mx<1e-3 or V<19.0005:print(it,'V',round(V,4),'valid',round(V-19*mx,4),'viol',round(mx,5),'p',p.round(3),'rows',h.getNumRow(),'lp',round(tl,1),round(time.time()-t0),flush=True)
    pickle.dump((V,mx,p,y,var,q,sd,CL,use),open(f'side_{tag}.pkl','wb'))
    if V<=18.5 or (V-19*mx>19.002 and mx<3e-4) or time.time()-t0>TL or mx<2e-4:break
    if it%4==3:
        rv=np.array(h.getSolution().row_value);dead=np.nonzero(rv<-.08)[0].astype(np.int32);dead=dead[dead>0]
        if len(dead)>800:h.deleteRows(len(dead),dead)
    for i in range(c):add(*out[4*i+1:4*i+4])

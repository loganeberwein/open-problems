// Class-priced version with one price per side: args file eps T0 hi QB k corner left bottom right top inside. Proves mu(Q) <= price(class of Q)+EPS for every open unit square Q with centre in [lo,hi]^2 and tilt in (0,45deg].
// mu: line densities on quarter-grid segments and area densities on quarter cells (weights/W).  Coordinates are shifted by +2 (empty margin).
// Written as mu(Q) = 1 + lines(Q) + int_Q (rho-1)^+ - int_Q (1-rho)^+ ; on a box of squares the first two are taken on a rectangle Q+ containing
// all squares of the box, the last on a rectangle Q- contained in all of them.  Integer arithmetic (2^-36, outward) decides every box.
// Tilts tan(th/2)<=T0 use blown-up coordinates x = g/4 + u sin(th) near grid values.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;typedef long long ll;typedef __int128 LL;
static int QB=2;static const int SH=36;static const ll U=1LL<<SH;static const ll PAD=64;static const int MX=80;
static int NG;static ll W,EPSW;
struct Line{int pos;ll cum[MX+1];ll w[MX];};static vector<Line> VL,HL;
static ll cp[MX][MX+1],cm[MX][MX+1],rp[MX][MX],rm_[MX][MX];static bool anyp;
static inline ll fdiv(LL a,LL b){LL q=a/b;if(a%b&&((a<0)!=(b<0)))q--;return(ll)q;}static inline ll cdiv(LL a,LL b){return -fdiv(-a,b);}
static inline ll Cum(const Line&L,ll z){if(z<=0)return 0;ll i=z>>(SH-QB);if(i>=NG)return L.cum[NG];return L.cum[i]+L.w[i]*(z-(i<<(SH-QB)));}
static inline ll Cr(const ll*C,const ll*r,ll z){if(z<=0)return 0;ll i=z>>(SH-QB);if(i>=NG)return C[NG];return C[i]+r[i]*(z-(i<<(SH-QB)));}
// int over the rectangle (centre, half sides, direction) of the row density, times W, units 2^-SH ; error < 2^-26 W
static LL areaI(ll cx,ll cy,ll hu,ll hv,ll c,ll s,const ll (*C)[MX+1],const ll (*R)[MX]){
  ll X[5],Y[5];static const int sg[4][2]={{1,1},{-1,1},{-1,-1},{1,-1}};
  for(int i=0;i<4;i++){LL a=(LL)sg[i][0]*hu,b=(LL)sg[i][1]*hv;X[i]=cx+(ll)((a*c-b*s)>>SH);Y[i]=cy+(ll)((a*s+b*c)>>SH);}X[4]=X[0];Y[4]=Y[0];
  LL tot=0;const ll G=1LL<<(SH-QB);
  for(int e=0;e<4;e++){ll x0=X[e],y0=Y[e],x1=X[e+1],y1=Y[e+1],dx=x1-x0,dy=y1-y0;if(dy==0)continue;
    // crossings with x-lines and y-lines, merged
    ll gx=dx>0?(x0>>(SH-QB))+1:((x0-1)>>(SH-QB)),gy=dy>0?(y0>>(SH-QB))+1:((y0-1)>>(SH-QB));ll px=x0,py=y0;
    while(1){ll qx=x1,qy=y1;bool hx=dx!=0&&(dx>0?(gx*G<x1):(gx*G>x1)),hy=(dy>0?(gy*G<y1):(gy*G>y1));int k=0;
      if(hx&&hy){LL a=(LL)abs(gx*G-x0)*abs(dy),b=(LL)abs(gy*G-y0)*abs(dx);k=a<b?1:2;}else if(hx)k=1;else if(hy)k=2;
      if(k==1){qx=gx*G;qy=y0+(ll)((LL)dy*(qx-x0)/dx);gx+=dx>0?1:-1;}else if(k==2){qy=gy*G;qx=x0+(ll)((LL)dx*(qy-y0)/dy);gy+=dy>0?1:-1;}
      ll j=((py+qy)>>1)>>(SH-QB);if(j>=0&&j<NG)tot+=(LL)(qy-py)*((LL)Cr(C[j],R[j],px)+Cr(C[j],R[j],qx));
      px=qx;py=qy;if(!k)break;}}
  return tot>>(SH+1);}
static const int S3=SH;
static ll PR[4],PS[4];static ll KS; // prices (units 1/W), side of the target
// Upper bound for mu is compared with the least price of a class that can occur in the box.
// classes: 0 contains a corner of [0,K]^2; 1 meets >=2 side lines, no corner; 2 meets exactly one; 3 meets none
static ll minprice(ll cx,ll cy,ll hu,ll hv,ll gu,ll gv,ll c,ll s){ // Q+ half sides hu,hv ; Q- half sides gu,gv
  ll ex=(ll)(((LL)hu*c+(LL)hv*s)>>SH)+4,ey=(ll)(((LL)hu*s+(LL)hv*c)>>SH)+4,ix=gu>0&&gv>0?(ll)(((LL)gu*c+(LL)gv*s)>>SH)-4:-1,iy=gu>0&&gv>0?(ll)(((LL)gu*s+(LL)gv*c)>>SH)-4:-1;
  int may=0,must=0;bool A[4],M[4];bool c0=false,m0=false;ll lo=2*U,hi=2*U+KS;
  auto t=[&](int z,ll d,ll e,ll i){A[z]=d<e;M[z]=d<i;may+=A[z];must+=M[z];};t(0,llabs(cx-lo),ex,ix);t(1,llabs(cy-lo),ey,iy);t(2,llabs(cx-hi),ex,ix);t(3,llabs(cy-hi),ey,iy);
  for(int a=0;a<2;a++)for(int b=0;b<2;b++){ll dx=(a?hi:lo)-cx,dy=(b?hi:lo)-cy;ll u=(ll)(((LL)c*dx+(LL)s*dy)>>SH),v=(ll)((-(LL)s*dx+(LL)c*dy)>>SH);if(llabs(u)<hu+4&&llabs(v)<hv+4)c0=true;if(llabs(u)<gu-4&&llabs(v)<gv-4)m0=true;}
  ll p=(ll)4e18;if(c0)p=min(p,PR[0]);if(!m0){if(may>=2)p=min(p,PR[1]);for(int z=0;z<4;z++)if(A[z]&&must-M[z]==0)p=min(p,PS[z]);if(must==0)p=min(p,PR[3]);}return p;}
static bool okInt(ll cx,ll cy,ll dx,ll dy,ll tc,ll dt,LL lines,bool have,ll price=0){
  LL t2=((LL)tc*tc)>>SH;ll c=(ll)(((LL)(U-(ll)t2)<<SH)/(U+(ll)t2)),s=(ll)(((LL)(2*tc)<<SH)/(U+(ll)t2));
  ll ex=(ll)(((LL)c*dx+(LL)s*dy)>>SH)+16,ey=(ll)(((LL)s*dx+(LL)c*dy)>>SH)+16;ll hu=U/2+dt+2+ex+PAD,hv=U/2+dt+2+ey+PAD;LL tot=lines;
  if(!have){if(s<=0)return false;tot=0;
    auto chord=[&](ll d,bool vert,ll&lo,ll&hi){ll l1,h1,l2,h2;LL Hu=(LL)hu<<SH,Hv=(LL)hv<<SH;
      if(vert){LL a=(LL)c*d,b=(LL)s*d;l1=fdiv(-Hu-a,s);h1=cdiv(Hu-a,s);l2=fdiv(-Hv+b,c);h2=cdiv(Hv+b,c);}
      else{LL a=(LL)s*d,b=(LL)c*d;l1=fdiv(-Hu-a,c);h1=cdiv(Hu-a,c);l2=fdiv(-Hv+b,s);h2=cdiv(Hv+b,s);}
      lo=max(l1,l2);hi=min(h1,h2);return hi>lo;};ll lo,hi;ll ext=U;
    for(auto&L:VL){ll d=((ll)L.pos<<(SH-QB))-cx;if(d>ext||d<-ext)continue;if(chord(d,true,lo,hi))tot+=Cum(L,cy+hi)-Cum(L,cy+lo);}
    for(auto&L:HL){ll d=((ll)L.pos<<(SH-QB))-cy;if(d>ext||d<-ext)continue;if(chord(d,false,lo,hi))tot+=Cum(L,cx+hi)-Cum(L,cx+lo);}}
  ll gu=U/2-dt-2-ex-PAD,gv=U/2-dt-2-ey-PAD;
  const LL LIM=(LL)EPSW+(LL)((have?price:minprice(cx,cy,hu,hv,gu,gv,c,s))-W)*U;
  const LL pa=(LL)W<<(SH-26);
  if(anyp)tot+=areaI(cx,cy,hu,hv,c,s,cp,rp)+pa;
  if(tot<=LIM)return true;
  if(gu<=0||gv<=0)return false;
  LL A=areaI(cx,cy,gu,gv,c,s,cm,rm_)-pa;if(A>0)tot-=A;return tot<=LIM;}
struct Box{ll x,y,t,dx,dy,dt;};static atomic<ll> fails(0);static int maxdep=0;
static void go(const Box&b,int dep,ll&nl){if(dep>maxdep)maxdep=dep;
  if(okInt(b.x,b.y,b.dx,b.dy,b.t,b.dt,0,false)){nl++;return;}
  if(dep>45){fails++;
    #pragma omp critical
    if(fails<5)printf("FAIL x=%.5f y=%.5f t=%.6f\n",b.x/(double)U-2,b.y/(double)U-2,b.t/(double)U);
    return;}
  if(fails>20)return;Box a=b,c=b;
  if(b.dt>=b.dx&&b.dt>=b.dy){a.dt=c.dt=b.dt/2;a.t-=a.dt;c.t+=c.dt;}else if(b.dx>=b.dy){a.dx=c.dx=b.dx/2;a.x-=a.dx;c.x+=c.dx;}else{a.dy=c.dy=b.dy/2;a.y-=a.dy;c.y+=c.dy;}
  go(a,dep+1,nl);go(c,dep+1,nl);}
// ---- small tilt
struct I{ll a,b;};static inline I mul(I x,I y){LL p[4]={(LL)x.a*y.a,(LL)x.a*y.b,(LL)x.b*y.a,(LL)x.b*y.b};LL l=min(min(p[0],p[1]),min(p[2],p[3])),h=max(max(p[0],p[1]),max(p[2],p[3]));return{(ll)(l>>SH),(ll)(h>>SH)+1};}
static inline I add(I x,I y){return{x.a+y.a,x.b+y.b};}static inline I sub(I x,I y){return{x.a-y.b,x.b-y.a};}
struct TI{I t,s,c,T,ic2;};
static TI mkT(ll a,ll b){auto f=[&](ll t,ll*o){LL t2=(LL)t*t>>SH;o[0]=(ll)(((LL)2*t<<SH)/(U+(ll)t2));o[1]=(ll)(((LL)(U-(ll)t2)<<SH)/(U+(ll)t2));o[2]=(ll)(((LL)2*t<<SH)/(U-(ll)t2));o[3]=(ll)(((LL)(U+(ll)t2)<<SH)/(2*(U-(ll)t2)));};
  ll A[4],B[4];f(a,A);f(b,B);TI r;r.t={a,b};r.s={max(0LL,A[0]-4),B[0]+4};r.c={B[1]-4,A[1]+4};r.T={max(0LL,A[2]-4),B[2]+4};r.ic2={A[3]-4,B[3]+4};return r;}
struct Co{bool near;int g;I u,x;};
static inline bool chord3(const Co&X,int p,const TI&T,bool vert,I&lo,I&hi){I d=sub(I{(ll)p<<(SH-QB),(ll)p<<(SH-QB)},X.x);int side=0;const int HQ=1<<(QB-1);
  if(X.near){int D=p-X.g;if(abs(D)>HQ)return false;if(D==HQ)side=1;if(D==-HQ)side=-1;}else if(p<X.g-HQ+1||p>X.g+HQ)return false;
  I Td=mul(T.T,d);if(!vert)Td={-Td.b,-Td.a};lo=add({-T.ic2.b,-T.ic2.a},Td);hi=add(T.ic2,Td);
  if(side){I cu=mul(T.c,X.u),h={T.t.a>>1,(T.t.b>>1)+1},n={-cu.b,-cu.a},m={-h.b,-h.a};I l=lo,k=hi;
    if(vert){if(side<0)l=add(m,cu);else k=add(h,cu);}else{if(side<0)k=add(h,n);else l=add(m,n);}
    lo={max(lo.a,l.a),max(lo.b,l.b)};hi={min(hi.a,k.a),min(hi.b,k.b)};}
  lo.a-=8;hi.b+=8;return hi.b>lo.a;}
static bool setc(int k,int g,ll a,ll b,const TI&T,Co&C){C.near=k;C.g=g;if(k){C.u={a,b};C.x=add({(ll)g<<(SH-QB),(ll)g<<(SH-QB)},mul(T.s,C.u));C.x.a-=2;C.x.b+=2;return true;}
  ll m=(T.s.a>>1)-2,l=((ll)g<<(SH-QB))+m,h=((ll)(g+1)<<(SH-QB))-m;a=max(a,l);b=min(b,h);if(a>b)return false;C.x={a,b};C.u={0,0};return true;}
// least price of a class that can occur, small tilts, scaled coordinates
static ll minprice3(const Co&X,const Co&Y,const TI&T){const int HQ=1<<(QB-1),L[2]={2<<QB,(int)((2*U+KS)>>(SH-QB))};int may=0,must=0;bool A[4]={0,0,0,0},M[4]={0,0,0,0};ll h1=(U-T.t.b)/2-2,h2=(U-T.t.a)/2+2; // (1-t)/2
  for(int k=0;k<2;k++){const Co&C=k?Y:X;for(int e=0;e<2;e++){int p=L[e],D=p-C.g;int may0=may,must0=must;if(C.near){if(abs(D)<HQ){may++;must++;}else if(D==-HQ){if(C.u.a<h2)may++;if(C.u.b<h1)must++;}else if(D==HQ){if(C.u.b>-h2)may++;if(C.u.a>-h1)must++;}}
      else if(p>=C.g-HQ+1&&p<=C.g+HQ){may++;must++;}A[k+2*e]=may>may0;M[k+2*e]=must>must0;}}
  bool c0=false,m0=false;for(int p:L)for(int q:L){int dx=p-X.g,dy=q-Y.g;bool ma,mu;
    if(X.near&&Y.near&&abs(dx)==HQ&&abs(dy)==HQ){int ex=dx>0?1:-1,ey=dy>0?1:-1;I cu=mul(T.c,X.u),cv=mul(T.c,Y.u),su=mul(T.s,X.u),sv=mul(T.s,Y.u);
      ll ta=T.t.a/2,tb=T.t.b/2+1;I a,b; // a: ex*(..)<0 , b likewise ; written so that the condition is a<0, b<0
      I base={-cu.b+ey*(U/2)-sv.b,-cu.a+ey*(U/2)-sv.a};if(ex>0)a={base.a-tb,base.b-ta};else a={-(base.b+tb),-(base.a+ta)};
      I bs={-ex*(U/2)+su.a-cv.b,-ex*(U/2)+su.b-cv.a};if(ey>0)b={bs.a-tb,bs.b-ta};else b={-(bs.b+tb),-(bs.a+ta)};
      ma=a.a<8&&b.a<8;mu=a.b<-8&&b.b<-8;}
    else{I lo,hi;ma=false;mu=false;bool v=chord3(X,p,T,true,lo,hi);if(v){I d=sub({(ll)q<<(SH-QB),(ll)q<<(SH-QB)},Y.x);v=d.b>=lo.a&&d.a<=hi.b;if(d.a>lo.b+8&&d.b<hi.a-8)mu=true;}
      bool h=chord3(Y,q,T,false,lo,hi);if(h){I d=sub({(ll)p<<(SH-QB),(ll)p<<(SH-QB)},X.x);h=d.b>=lo.a&&d.a<=hi.b;if(d.a>lo.b+8&&d.b<hi.a-8)mu=true;}ma=v&&h;}
    if(ma)c0=true;if(mu)m0=true;}
  ll P=(ll)4e18;if(c0)P=min(P,PR[0]);if(!m0){if(may>=2)P=min(P,PR[1]);for(int z=0;z<4;z++)if(A[z]&&must-M[z]==0)P=min(P,PS[z]);if(must==0)P=min(P,PR[3]);}return P;}
struct B3{int kx,gx,ky,gy;ll xa,xb,ya,yb,ta,tb;};static ll sfail=0;
static void go3(const B3&b,int dep,ll&nl){TI T=mkT(b.ta,b.tb);Co X,Y;if(!setc(b.kx,b.gx,b.xa,b.xb,T,X)||!setc(b.ky,b.gy,b.ya,b.yb,T,Y)){nl++;return;}
  LL tot=0;I lo,hi;
  for(auto&L:VL)if(chord3(X,L.pos,T,true,lo,hi))tot+=max(0LL,Cum(L,Y.x.b+hi.b)-Cum(L,Y.x.a+lo.a));
  for(auto&L:HL)if(chord3(Y,L.pos,T,false,lo,hi))tot+=max(0LL,Cum(L,X.x.b+hi.b)-Cum(L,X.x.a+lo.a));
  if(okInt((X.x.a+X.x.b)>>1,(Y.x.a+Y.x.b)>>1,((X.x.b-X.x.a)>>1)+1,((Y.x.b-Y.x.a)>>1)+1,(b.ta+b.tb)>>1,((b.tb-b.ta)>>1)+1,tot,true,minprice3(X,Y,T))){nl++;return;}
  if(dep>45){
    #pragma omp critical
    {if(sfail<5)printf("SFAIL kx%d gx%d ky%d gy%d x %.4f y %.4f t %.6f lines %.5f\n",b.kx,b.gx-8,b.ky,b.gy-8,b.xa/(double)U,b.ya/(double)U,b.tb/(double)U,(double)tot/W/U);sfail++;}return;}
  if(sfail>20)return;double wx=b.xb-b.xa,wy=b.yb-b.ya,wt=(b.tb-b.ta)*3.;B3 p=b,q=b;
  if(wt>=wx&&wt>=wy)p.tb=q.ta=(b.ta+b.tb)/2;else if(wx>=wy)p.xb=q.xa=(b.xa+b.xb)>>1;else p.yb=q.ya=(b.ya+b.yb)>>1;
  go3(p,dep+1,nl);go3(q,dep+1,nl);}
int main(int ac,char**av){ // file eps(1e-6 units) T0 hi
  ifstream in(av[1]);QB=atoi(av[5]);{ll k=atoll(av[6]);KS=k*U;PR[0]=atoll(av[7]);PR[1]=(ll)1<<40;for(int i=0;i<4;i++)PS[i]=atoll(av[8+i]);PR[3]=atoll(av[12]);}ll en=llround(atof(av[2])*1e6);double T0=atof(av[3]),HI=atof(av[4]);in>>W>>NG;
  auto rd=[&](vector<Line>&O){int n;in>>n;while(n--){Line L;in>>L.pos;L.cum[0]=0;for(int j=0;j<NG;j++){in>>L.w[j];L.cum[j+1]=L.cum[j]+L.w[j]*(U>>QB);}O.push_back(L);}};rd(VL);rd(HL);
  anyp=false;for(int j=0;j<NG;j++){cp[j][0]=cm[j][0]=0;for(int i=0;i<NG;i++){ll r;in>>r;rp[j][i]=max(0LL,r-W);rm_[j][i]=max(0LL,W-r);if(rp[j][i])anyp=true;cp[j][i+1]=cp[j][i]+rp[j][i]*(U>>QB);cm[j][i+1]=cm[j][i]+rm_[j][i]*(U>>QB);}}
  if(!in){puts("bad file");return 1;}EPSW=(ll)((LL)en*W*U/1000000);
  double z=omp_get_wtime();ll lo=2*U-(ll)(.7072*U),hi=2*U+(ll)(HI*U)+4,NL=0;
  {vector<B3> v;ll R=(ll)(.55*U),Q=(U>>QB),TT=(ll)(T0*U)+64;int g0=(int)(lo/Q),g1=(int)(hi/Q)+1;
   for(int kx=0;kx<2;kx++)for(int gx=g0;gx<=g1;gx++)for(int ky=0;ky<2;ky++)for(int gy=g0;gy<=g1;gy++){if((!kx&&gx==g1)||(!ky&&gy==g1))continue;
     B3 b{kx,gx,ky,gy,kx?-R:gx*Q,kx?R:(gx+1)*Q,ky?-R:gy*Q,ky?R:(gy+1)*Q,0,0};for(int i=0;i<4;i++){b.ta=TT*i/4;b.tb=TT*(i+1)/4;v.push_back(b);}}
   #pragma omp parallel for schedule(dynamic) reduction(+:NL)
   for(size_t i=0;i<v.size();i++){ll n=0;go3(v[i],0,n);NL+=n;}
   printf("eps %.6f small tilts (t<=%.4f): %lld boxes %s %.0fs\n",en*1e-6,T0,NL,sfail?"NOT PROVED":"PROVED",omp_get_wtime()-z);fflush(stdout);if(sfail)return 1;}
  int NX=max(8,(int)((hi-lo)/(double)U*8)),NT=16;ll T1=(ll)(.41422*U),t0=(ll)(T0*U),dx=(hi-lo)/(2*NX)+1,dt=(T1-t0)/(2*NT)+1;NL=0;
  #pragma omp parallel for collapse(3) schedule(dynamic,8) reduction(+:NL)
  for(int k=0;k<NT;k++)for(int i=0;i<NX;i++)for(int j=0;j<NX;j++){Box b;b.dx=b.dy=((dx>>20)+1)<<20;b.dt=((dt>>20)+1)<<20;b.x=lo+dx*(2*i+1);b.y=lo+dx*(2*j+1);b.t=t0+dt*(2*k+1);ll n=0;go(b,0,n);NL+=n;}
  printf("other tilts: %lld boxes, max depth %d %s %.0fs\n",NL,maxdep,fails?"NOT PROVED":"PROVED",omp_get_wtime()-z);return fails>0;}

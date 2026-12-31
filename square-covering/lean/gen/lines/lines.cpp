// Shared-box verifier for line measures on the quarter grid.  All arithmetic is exact on integers; coordinates in units 2^-24.
// A box = offset (x,y) in the quarter cell [0,1/4)^2 (or scaled offset u near a grid line) x tilt interval.  For a box the chords of an enclosing
// rectangle with the lines x=i/4 and y=j/4 are computed once; then the mass is bounded for all translates by quarters and all given measures.
// usage: lines treefile sample file1 file2 ...   (sample=1: everything; sample=m: every m-th root box)
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;typedef long long ll;typedef __int128 LL;
static const int SH=24;static const ll U=1LL<<SH,Q=U/4;static const int TB=20;static const ll TU=1LL<<TB; // tilt tan(th/2)=p/2^20
static inline ll fl(LL a,LL b){LL q=a/b;if(a%b&&((a<0)!=(b<0)))q--;return(ll)q;}static inline ll ce(LL a,LL b){return -fl(-a,b);}
struct World{int n;ll W,lim;vector<vector<ll>> w,c;};static vector<World> WS; // lim in W*2^-24 units
static inline ll Cum(const World&o,int a,ll z){if(z<=0)return 0;ll j=z>>(SH-2);if(j>=o.n)return o.c[a][o.n];return o.c[a][j]+o.w[a][j]*(z-j*Q);}
struct Ch{int i;ll lo,hi;};typedef vector<Ch> VC;
// all translates (gx,gy): lines x=(gx+i)/4 ... target coordinates of the offset point are (gx/4+x, gy/4+y)
static bool translates(const VC&v,const VC&h){static thread_local int lw=0,lx=0,ly=0;
  auto one=[&](const World&o,int gx,int gy){ll m=0;for(auto&e:v){int a=gx+e.i;if(a>=0&&a<=o.n)m+=Cum(o,a,gy*Q+e.hi)-Cum(o,a,gy*Q+e.lo);}for(auto&e:h){int a=gy+e.i;if(a>=0&&a<=o.n)m+=Cum(o,a,gx*Q+e.hi)-Cum(o,a,gx*Q+e.lo);}return m<=o.lim;};
  if(!one(WS[lw],lx,ly))return false;
  for(int w=0;w<(int)WS.size();w++){auto&o=WS[w];int m=o.n+3;for(int gx=-4;gx<=m;gx++)for(int gy=-4;gy<=m;gy++)if(!one(o,gx,gy)){lw=w;lx=gx;ly=gy;return false;}}return true;}
struct Box{ll x,y,t,dx,dy,dt;}; // centre, half widths; t,dt in 2^-20
static bool ok(const Box&b){ll C=TU*TU-b.t*b.t,S=2*b.t*TU,D=TU*TU+b.t*b.t;ll dt=b.dt<<(SH-TB);ll hu=U/2+dt+ce((LL)C*b.dx+(LL)S*b.dy,D),hv=U/2+dt+ce((LL)S*b.dx+(LL)C*b.dy,D);VC v,h;
  for(int i=-3;i<=4;i++){LL d=i*Q-b.x;ll lo=max(fl(-(LL)hu*D-C*d,S),fl(-(LL)hv*D+S*d,C)),hi=min(ce((LL)hu*D-C*d,S),ce((LL)hv*D+S*d,C));if(hi>lo)v.push_back({i,b.y+lo,b.y+hi});
    d=i*Q-b.y;lo=max(fl(-(LL)hu*D-S*d,C),fl(-(LL)hv*D+C*d,S));hi=min(ce((LL)hu*D-S*d,C),ce((LL)hv*D+C*d,S));if(hi>lo)h.push_back({i,b.x+lo,b.x+hi});}
  return translates(v,h);}
struct B3{int kx,ky;ll xa,xb,ya,yb,ta,tb;}; // k=1: u-interval (units 2^-24), x=u*sin ; k=0: x-interval, distance to grid >= sin/2
struct I{ll a,b;};static inline I mul(I x,I y){LL p[4]={(LL)x.a*y.a,(LL)x.a*y.b,(LL)x.b*y.a,(LL)x.b*y.b};LL l=min(min(p[0],p[1]),min(p[2],p[3])),h=max(max(p[0],p[1]),max(p[2],p[3]));return{fl(l,U),ce(h,U)};}
static bool ok3(const B3&b){LL T2=(LL)TU*TU;auto f=[&](ll t,int w,bool up)->ll{LL n,d;LL t2=(LL)t*t;if(w==0){n=(LL)2*t*TU;d=T2+t2;}else if(w==1){n=T2-t2;d=T2+t2;}else if(w==2){n=(LL)2*t*TU;d=T2-t2;}else{n=T2+t2;d=2*(T2-t2);}return up?ce(n*U,d):fl(n*U,d);};
  I s={f(b.ta,0,0),f(b.tb,0,1)},c={f(b.tb,1,0),f(b.ta,1,1)},T={f(b.ta,2,0),f(b.tb,2,1)},ic={f(b.ta,3,0),f(b.tb,3,1)};ll ha=b.ta<<(SH-TB-1),hb=b.tb<<(SH-TB-1); // t/2
  auto co=[&](int k,ll a,ll e,I&X)->bool{if(k){X=mul(s,{a,e});return true;}ll m=s.a/2;a=max(a,m);e=min(e,Q-m);X={a,e};return a<=e;};I X,Y;if(!co(b.kx,b.xa,b.xb,X)||!co(b.ky,b.ya,b.yb,Y))return true;VC v,h;
  auto chord=[&](int k,I Z,I u,int p,bool vert,ll&lo,ll&hi){if(k?abs(p)>2:(p<-1||p>2))return false;I d={p*Q-Z.b,p*Q-Z.a};I Td=mul(T,d);if(!vert)Td={-Td.b,-Td.a};lo=-ic.b+Td.a;hi=ic.b+Td.b;
    if(k&&abs(p)==2){I cu=mul(c,u);if(vert){if(p<0)lo=max(lo,-hb+cu.a);else hi=min(hi,hb+cu.b);}else{if(p<0)hi=min(hi,hb-cu.a);else lo=max(lo,-hb-cu.b);}}return hi>lo;};
  for(int p=-2;p<=2;p++){ll lo,hi;if(chord(b.kx,X,{b.xa,b.xb},p,true,lo,hi))v.push_back({p,Y.a+lo,Y.b+hi});if(chord(b.ky,Y,{b.ya,b.yb},p,false,lo,hi))h.push_back({p,X.a+lo,X.b+hi});}
  return translates(v,h);}
static atomic<ll> fail(0);
static void go(const Box&b,int dep,string&o){if(ok(b)){o+='0';return;}if(dep>44||fail>5){fail++;return;}Box a=b,c=b;ll tt=b.dt<<(SH-TB);
  if(tt>=b.dx&&tt>=b.dy&&b.dt>1){o+='1';a.dt=c.dt=b.dt/2;a.t-=a.dt;c.t+=c.dt;}else if(b.dx>=b.dy){o+='2';a.dx=c.dx=b.dx/2;a.x-=a.dx;c.x+=c.dx;}else{o+='3';a.dy=c.dy=b.dy/2;a.y-=a.dy;c.y+=c.dy;}go(a,dep+1,o);go(c,dep+1,o);}
static void go3(const B3&b,int dep,string&o){if(ok3(b)){o+='0';return;}if(dep>44||fail>5){if(fail<4)printf("fail k%d%d x %.4f y %.4f t %.6f\n",b.kx,b.ky,b.xa/(double)U,b.ya/(double)U,b.tb/(double)TU);fail++;return;}B3 a=b,c=b;ll wx=b.xb-b.xa,wy=b.yb-b.ya,wt=((b.tb-b.ta)<<(SH-TB))*3;
  if(wt>=wx&&wt>=wy&&b.tb-b.ta>1){o+='1';a.tb=c.ta=(b.ta+b.tb)/2;}else if(wx>=wy){o+='2';a.xb=c.xa=(b.xa+b.xb)>>1;}else{o+='3';a.yb=c.ya=(b.ya+b.yb)>>1;}go3(a,dep+1,o);go3(c,dep+1,o);}
int main(int ac,char**av){int smp=atoi(av[2]);for(int i=3;i<ac;i++){ifstream f(av[i]);World o;ll k,e;f>>k>>o.W>>e;o.n=4*k;o.w.assign(o.n+1,vector<ll>(o.n));o.c.assign(o.n+1,vector<ll>(o.n+1,0));for(int a=0;a<=o.n;a++)for(int j=0;j<o.n;j++){f>>o.w[a][j];o.c[a][j+1]=o.c[a][j]+o.w[a][j]*Q;}o.lim=fl((LL)o.W*(1000000+e)*U,1000000);WS.push_back(o);}
  double z=omp_get_wtime();const ll T0=TU/16; // small tilts: t<=1/16
  vector<string> O;vector<B3> R3;for(int kx=0;kx<2;kx++)for(int ky=0;ky<2;ky++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int m=0;m<4;m++){
    // quarter turns: near-near u,v>=0 ; near-mid u>=0 ; mid-mid x,y<=1/8 ; mid-near is a quarter turn of near-mid
    if(!kx&&ky)continue;if(kx&&i<2)continue;if(kx&&ky&&j<2)continue;if(!kx&&!ky&&(i>1||j>1))continue;ll P=(9*U)/16;auto r=[&](int k,int i,ll&a,ll&b){if(k){a=-P+i*(P/2);b=a+P/2;}else{a=i*(Q/4);b=a+Q/4;}};B3 b;b.kx=kx;b.ky=ky;r(kx,i,b.xa,b.xb);r(ky,j,b.ya,b.yb);b.ta=T0*m/4;b.tb=T0*(m+1)/4;R3.push_back(b);}
  O.assign(R3.size(),"");
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<R3.size();i++)if((i*37+5)%smp==0)go3(R3[i],0,O[i]);
  auto cnt=[&]{ll n=0;for(auto&s:O)n+=count(s.begin(),s.end(),'0');return n;};ofstream f(av[1]);
  printf("small tilts: %lld boxes (x%d) %s %.0fs\n",cnt(),smp,fail?"FAIL":"PROVED",omp_get_wtime()-z);fflush(stdout);for(size_t i=0;i<O.size();i++)f<<"S "<<i<<" "<<O[i]<<"\n";
  // regular tilts [1/16, 0.4142136]: 46 slabs of width 2^-7
  vector<Box> RB;for(int m=0;m<46;m++)for(int i=0;i<1;i++)for(int j=0;j<1;j++)RB.push_back({Q/4*(2*i+1),Q/4*(2*j+1),T0+(2*m+1)*(TU>>8),Q/4,Q/4,TU>>8});O.assign(RB.size(),"");
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<RB.size();i++)if((i*37+5)%smp==0)go(RB[i],0,O[i]);
  printf("other tilts: %lld boxes (x%d) %s %.0fs\n",cnt(),smp,fail?"FAIL":"PROVED",omp_get_wtime()-z);for(size_t i=0;i<O.size();i++)f<<"R "<<i<<" "<<O[i]<<"\n";}

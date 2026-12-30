// Exact-arithmetic side check, tilts T1<=tan(th/2)<=sqrt2-1.  Fixed point 2^-40, outward rounding.
// Half-plane measure mu: density al_i on layers i (heights [i/4,(i+1)/4]), 1 above 3, integer vertical lines lam_i, horizontals at j/4 with density
// bn_j within 1/4 of the integers, bf_j elsewhere.  mu(Q) = 1 - D(Q) + L(Q); L = lines, D = sum_h g_h area(Q below h), g_h>=0.
// For a slab of tilts, L is taken on the square of side rho, D on the square of side 1/rho (same centre).  Max over positions is at vertices of
// the break-line arrangement; on the ranges where -D is concave, chords on n pieces plus the sagitta are used.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;typedef long long ll;typedef __int128 LL;
static const int S=40;static const ll U=1LL<<S;static const double DU=(double)U;
static ll W;static ll lam[13],al[13],bn[13],bf[13],cum[14];static ll gm[14]; // gm[h]
static inline ll fl(LL a,LL b){LL q=a/b;if(a%b&&((a<0)!=(b<0)))q--;return(ll)q;}static inline ll ce(LL a,LL b){return -fl(-a,b);}
static inline LL Cum(ll z){if(z<=0)return 0;ll i=z>>(S-2);if(i>=12)return cum[12];return (LL)cum[i]+(LL)lam[i]*(z-(i<<(S-2)));}
static inline LL F(int j,ll z){ll m=z>>S;ll f=z-(m<<S);ll q=U/4;LL per=(LL)(bn[j]+bf[j])*(U/2);LL r;if(f<=q)r=(LL)bn[j]*f;else if(f<=3*q)r=(LL)bn[j]*q+(LL)bf[j]*(f-q);else r=(LL)bn[j]*(f-2*q)+(LL)bf[j]*2*q;return (LL)m*per+r;}
struct Sl{ll c,s;ll ip,im;double cd,sd,rp,rm;}; // ip = half side of Q+ (rounded up + pad), im = half side of Q-
static const ll PAD=1<<10;
// upper bound of (mu-1)*W in units 2^-S at centre (x,y)
static LL val(const Sl&q,ll x,ll y,int n){LL tot=0;ll c=q.c,s=q.s,h=q.ip;
  auto ch=[&](ll d,bool vert,ll&lo,ll&hi){LL H=(LL)h<<S;ll l1,l2,h1,h2;LL a=(LL)(vert?c:s)*d,b=(LL)(vert?s:c)*d;
    if(vert){l1=fl(-H-a,s);h1=ce(H-a,s);l2=fl(-H+b,c);h2=ce(H+b,c);}else{l1=fl(-H-a,c);h1=ce(H-a,c);l2=fl(-H+b,s);h2=ce(H+b,s);}
    lo=max(l1,l2);hi=min(h1,h2);return hi>lo;};
  ll ext=(ll)(((LL)h*(c+s))>>S)+2;ll lo,hi;
  for(ll m=((x-ext)>>S);(m<<S)<=x+ext;m++)if(ch((m<<S)-x,true,lo,hi))tot+=max((LL)0,Cum(y+hi)-Cum(y+lo));
  for(int j=0;j<12;j++){ll d=(ll)j*(U/4)-y;if(d>ext||d<-ext||(!bn[j]&&!bf[j]))continue;if(ch(d,false,lo,hi))tot+=F(j,x+hi)-F(j,x+lo);}
  // deficit on Q-: lower bound. area below height z above the lowest vertex
  ll e=(ll)(((LL)q.im*2*s)>>S),f=(ll)(((LL)q.im*2*c)>>S),T=e+f;ll y0=y+((T+1)>>1)+4; y0=y-(T>>1)+4; // upper bound of lowest vertex height
  LL sc2=2*(((LL)s*c)>>S)+4;ll side=2*q.im;ll A1=(ll)(((LL)side*side)>>S); // area
  LL D=0;for(int k=0;k<=12;k++)if(gm[k]){ll z=(ll)k*(U/4)-y0;if(z<=0)continue;LL a;
      if(z>=T)a=A1-4;
      else if(z<=e){a=((LL)z*z)/sc2-4; // minus sagitta of the chord on pieces of length e/n
         a-=((LL)e*e)/(((LL)4*n*n)*(sc2/2))+4;}   // z^2/(2sc): second derivative 1/(sc), sagitta (e/n)^2/(8sc)
      else if(z<=f){a=((LL)e*e)/sc2+(((LL)(z-e)*side)/c)-8;}
      else{LL r=T-z;a=A1-(r*r)/(sc2-8)-8;}
      if(a<0)a=0;D+=(LL)gm[k]*a;}
  return tot-D;}
static double slab(double t,double dt,int n,ll&cnt,double*arg){ // returns max of mu-1 (double), all candidates
  // t rational: represent c,s by fixed point (error<4 units covered by PAD)
  Sl q;double D=1+t*t;q.cd=(1-t*t)/D;q.sd=2*t/D;ll T=llround(t*DU);LL t2=((LL)T*T)>>S;q.c=(ll)(((LL)(U-(ll)t2)<<S)/(U+(ll)t2));q.s=(ll)(((LL)(2*T)<<S)/(U+(ll)t2));
  ll d=(ll)ceil(dt*DU)+1;q.ip=U/2+d+PAD;ll rho=U+2*d+2;q.im=(ll)(((LL)(U/2)<<S)/rho)-PAD;double rp=2*q.ip/DU,rm=2*q.im/DU,c=q.cd,s=q.sd;
  // coordinates: lowest vertex of Q+ (X,Y); centre = vertex + rp/2*(c-s, c+s)
  double ox=rp/2*(c-s),oy=rp/2*(c+s);double off=(rp-rm)/2*(c+s);const double top=2.75; // for Y>=2.75 no line meets Q
  vector<double> hor,ver;for(int j=0;j<12;j++)for(double v:{0.,s*rp,c*rp,(c+s)*rp})hor.push_back(j*.25-v);
  for(int k=0;k<=12;k++)if(gm[k])for(double v:{0.,s*rm,c*rm,(c+s)*rm})hor.push_back(k*.25-off-v);
  for(int k=0;k<=12;k++)if(gm[k])for(int i=1;i<n;i++)hor.push_back(k*.25-off-s*rm*i/n);
  double ylo=-(c+s)*rp;hor.push_back(ylo);hor.push_back(top);
  {vector<double> h2;for(double h:hor)if(h>=ylo-1e-9&&h<=top+1e-9)h2.push_back(h);sort(h2.begin(),h2.end());hor.clear();for(double h:h2)if(hor.empty()||h>hor.back()+1e-13)hor.push_back(h);}
  for(double v:{0.,c*rp,(c-s)*rp,-s*rp})for(int m=-1;m<=3;m++){double x=m-v;if(x>=-1e-9&&x<=1+1e-9)ver.push_back(x);}ver.push_back(0);ver.push_back(1);
  LL best=-((LL)1<<100);auto test=[&](double X,double Y){if(X<-1e-9||X>1+1e-9||Y<ylo-1e-9||Y>top+1e-9)return;cnt++;LL v=val(q,llround((X+ox)*DU),llround((Y+oy)*DU),n);if(v>best){best=v;arg[0]=X;arg[1]=Y;}};
  for(double X:ver)for(double Y:hor)test(X,Y);
  struct P{double p,h;};vector<P> pt;for(int m=-1;m<=2;m++)for(double o:{-.25,0.,.25})for(int j=0;j<=12;j++)pt.push_back({m+o,j*.25});
  auto in=[&](const P&p,double X,double Y){double u=(p.p-X)*c+(p.h-Y)*s,v=-(p.p-X)*s+(p.h-Y)*c;return u>=-1e-7&&u<=rp+1e-7&&v>=-1e-7&&v<=rp+1e-7;};
  double e[2]={0,rp};
  for(auto&p:pt)for(double w:e){ double A=c*p.h-s*p.p-w,B=c*p.p+s*p.h-w; // A: c Y - s X = A ; B: c X + s Y = B
    for(double Y:hor){double X=(c*Y-A)/s;if(in(p,X,Y))test(X,Y);X=(B-s*Y)/c;if(in(p,X,Y))test(X,Y);}
    for(double X:ver){double Y=(A+s*X)/c;if(in(p,X,Y))test(X,Y);Y=(B-c*X)/s;if(in(p,X,Y))test(X,Y);}
    for(auto&r:pt){double dd=(p.p-r.p)*(p.p-r.p)+(p.h-r.h)*(p.h-r.h);if(dd>2*rp*rp+1e-6)continue;for(double w2:e){double B2=c*r.p+s*r.h-w2;double X=c*B2-s*A,Y=s*B2+c*A;if(in(p,X,Y)&&in(r,X,Y))test(X,Y);}}}
  return (double)best/W/DU;}
int main(int ac,char**av){ifstream f(av[1]);f>>W;auto rd=[&](ll*a){for(int i=0;i<12;i++)f>>a[i];a[12]=0;};rd(lam);rd(al);rd(bn);rd(bf);al[12]=W;
  cum[0]=0;for(int i=0;i<12;i++)cum[i+1]=cum[i]+lam[i]*(U/4);for(int k=0;k<=12;k++){gm[k]=al[k]-(k?al[k-1]:0);if(gm[k]<0){puts("need increasing al");return 1;}}
  double T1=atof(av[2]),TE=.4142136;int n=ac>3?atoi(av[3]):5;ofstream out(ac>4?av[4]:"/dev/null");out.precision(17);
  int NB=16;vector<vector<array<double,3>>> R(NB);atomic<ll> C(0);atomic<bool> bad(false);double t0=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,1)
  for(int b=0;b<NB;b++){double lo=T1*pow(TE/T1,b/(double)NB),hi=T1*pow(TE/T1,(b+1)/(double)NB)+1e-12;double t=lo,d=lo*2e-3;ll c=0;
    while(t<hi&&!bad){double ar[2];double v;double tc;
      while(1){tc=t+d;v=slab(tc,d,n,c,ar);if(v<=-1e-9)break;d*=.6;if(d<t*1e-6){bad=true;printf("FAIL t=%.6f v=%.3e at X=%.5f Y=%.5f\n",tc,v,ar[0],ar[1]);break;}}
      R[b].push_back({tc,d,v});t=tc+d*(1-1e-9);d*=1.4;}
    C+=c;}
  size_t N=0;double mx=-1;for(auto&r:R)for(auto&a:r){N++;mx=max(mx,a[2]);out<<a[0]<<" "<<a[1]<<"\n";}
  printf("slabs %zu candidates %lld largest bound %.3e %s %.0fs\n",N,(ll)C,mx,bad?"NOT PROVED":"PROVED",omp_get_wtime()-t0);}

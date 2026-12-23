// Rigorous verification of inequalities (S) and (C) for tilt angles theta with  tan(theta/2) in [61/2048, 849/2048]  (contains theta in [0.06, pi/4]).
// Interval arithmetic: rounding mode is FE_UPWARD for the whole run; an interval stores (-lo, hi).
// Build: g++ -O2 -frounding-math -fopenmp verify_gadget.cpp -o verify_gadget     Run: ./verify_gadget
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <vector>
#include <algorithm>
#include <omp.h>
struct I{double n,h;};                       // represents [-n, h]
static inline I mk(double x){return {-x,x};}
static inline I operator+(I a,I b){return {a.n+b.n,a.h+b.h};}
static inline I operator-(I a){return {a.h,a.n};}
static inline I operator-(I a,I b){return a+(-b);}
static inline double mx(double a,double b){return a>b?a:b;}
static inline I operator*(I a,I b){          // upper bounds of -(products) and products, all rounded up
  double al=-a.n,bl=-b.n;
  double h=mx(mx(al*bl,al*b.h),mx(a.h*bl,a.h*b.h));
  double n=mx(mx(a.n*bl,a.n*b.h),mx((-a.h)*bl,(-a.h)*b.h));
  return {n,h};}
static inline I inv(I a){                    // requires lo>0
  double lo=-a.n; if(!(lo>0)){printf("bad inverse\n");std::exit(2);}
  return {(-1.0)/a.h,1.0/lo};}
static inline I imax(I a,I b){return {std::min(a.n,b.n),mx(a.h,b.h)};}
static inline I imin(I a,I b){return {mx(a.n,b.n),std::min(a.h,b.h)};}
static const I Z={0,0};
static inline I rat(int p,int q){return mk(p)*inv(mk(q));}
static I lam[4],lamc[4],w[4],HALF,Q4[5];
// angle data
struct Ang{I c,s,ics,ct,tn;};                // cos, sin, 1/(cs), c/s, s/c
static Ang ang(double t){I T=mk(t),t2=T*T,one=mk(1);I d=inv(one+t2);Ang a;a.c=(one-t2)*d;a.s=(T+T)*d;a.ics=inv(a.c*a.s);a.ct=a.c*inv(a.s);a.tn=a.s*inv(a.c);return a;}
static inline I pp(I x){I y=imax(x,Z);return y*y*HALF;}
// area of the part of the (side L) square lying below height z above its lowest vertex
static I below(I z,I L,const Ang&a){I lc=L*a.c,ls=L*a.s;return (pp(z)-pp(z-lc)-pp(z-ls)+pp(z-lc-ls))*a.ics;}
static I mass(const I*l,I lo,I hi){I r=Z;for(int i=0;i<4;i++)r=r+l[i]*imax(Z,imin(hi,Q4[i+1])-imax(lo,Q4[i]));return r;}
// vertical chord at offset u from leftmost vertex -> heights above lowest vertex
static void vch(I u,I L,const Ang&a,I&lo,I&hi){I lc=L*a.c,ls=L*a.s;lo=imax(lc-u*a.ct,(u-ls)*a.tn);hi=imin(lc+u*a.tn,lc+ls-(u-lc)*a.ct);}
// horizontal chord at height v above lowest vertex -> offsets from leftmost vertex
static void hch(I v,I L,const Ang&a,I&lo,I&hi){I lc=L*a.c,ls=L*a.s;lo=imax(ls-v*a.tn,(v-lc)*a.ct);hi=imin(ls+v*a.ct,ls+lc-(v-ls)*a.tn);}
static I av(I pos,I L,const Ang&a,I sp){      // sp*|Q below 0| + int_Q w
  I r=sp*below(-pos,L,a);I prev=below(Q4[0]-pos,L,a);
  for(int i=0;i<4;i++){I nx=below(Q4[i+1]-pos,L,a);r=r+w[i]*(nx-prev);prev=nx;}return r;}
struct Box{double t,dt,x,dx,y,dy;};           // centre and half-widths (dyadic, exact)
static double rho(const Box&b){return std::sqrt(b.dx*b.dx+b.dy*b.dy)+b.dt;} // rounded up; dtheta/2 <= dt
static int okS(const Box&b){Ang a=ang(b.t);double r=rho(b);if(r>=.45)return 0;I L1=mk(1)+mk(r)+mk(r),L0=mk(1)-mk(r)-mk(r);
  I hs1=L1*(a.c+a.s)*HALF,hs0=L0*(a.c+a.s)*HALF;I xl=mk(b.x)-hs1,yb=mk(b.y)-hs1,yb0=mk(b.y)-hs0;I T=Z;
  for(int j=-2;j<=3;j++){I lo,hi;vch(mk(j)-xl,L1,a,lo,hi);T=T+mass(lam,lo+yb,hi+yb);}
  if(T.h<=0)return 1; I A=av(yb0,L0,a,mk(1));return -A.n>=T.h;}
static int okC(const Box&b){Ang a=ang(b.t);double r=rho(b);if(r>=.45)return 0;I L1=mk(1)+mk(r)+mk(r),L0=mk(1)-mk(r)-mk(r);
  I hs1=L1*(a.c+a.s)*HALF,hs0=L0*(a.c+a.s)*HALF;I xl=mk(b.x)-hs1,yb=mk(b.y)-hs1;
  if(-xl.n>=0&&-yb.n>=0)return 1;             // all squares of the box lie in the quadrant: (S) applied twice
  I T1=Z,T2=Z;for(int j=0;j<=3;j++){I lo,hi;vch(mk(j)-xl,L1,a,lo,hi);T1=T1+mass(j?lam:lamc,lo+yb,hi+yb);hch(mk(j)-yb,L1,a,lo,hi);T2=T2+mass(j?lam:lamc,lo+xl,hi+xl);}
  if(T1.h<=0||T2.h<=0)return 1;               // reduces to (S)
  I A=av(mk(b.x)-hs0,L0,a,HALF)+av(mk(b.y)-hs0,L0,a,HALF);return -A.n>=(T1+T2).h;}
static bool run(const char*name,int(*ok)(const Box&),double x0,double x1,double y0,double y1){
  // Exact dyadic grid: every centre and half-width below, and after each bisection, is a double without rounding.
  // t-cells: width 1/1024 covering [61/2048, 849/2048], which contains [0.0298, sqrt(2)-1].  x,y-cells: width 1/16.
  std::vector<Box> st;
  for(int i=0;i<394;i++)for(int j=0;j<(int)((x1-x0)*16);j++)for(int k=0;k<(int)((y1-y0)*16);k++){Box b;b.dt=1./2048;b.dx=b.dy=1./32;
    b.t=(62+2*i)/2048.;b.x=x0+(2*j+1)/32.;b.y=y0+(2*k+1)/32.;st.push_back(b);}
  long tot=0,acc=0;int maxd=0;bool fail=false;
  #pragma omp parallel
  {fesetround(FE_UPWARD);
   #pragma omp for schedule(dynamic,64) reduction(+:tot,acc) reduction(max:maxd)
   for(long q=0;q<(long)st.size();q++){std::vector<std::pair<Box,int>> s{{st[q],0}};
     while(!s.empty()&&!fail){auto [b,d]=s.back();s.pop_back();tot++;maxd=std::max(maxd,d);if(ok(b)){acc++;continue;}
       if(d>90){
         #pragma omp critical
         {fail=true;printf("%s FAIL at t=%.10f x=%.8f y=%.8f\n",name,b.t,b.x,b.y);}
         break;}
       // bisect the widest side (exact in binary floating point; depth is capped far below 50 bits)
       Box u=b,v=b;const double g=.5;
       if(b.dt>=b.dx&&b.dt>=b.dy){double h=b.dt*.5;u.t=b.t-h;v.t=b.t+h;u.dt=v.dt=b.dt*g;}
       else if(b.dx>=b.dy){double h=b.dx*.5;u.x=b.x-h;v.x=b.x+h;u.dx=v.dx=b.dx*g;}
       else{double h=b.dy*.5;u.y=b.y-h;v.y=b.y+h;u.dy=v.dy=b.dy*g;}
       s.push_back({u,d+1});s.push_back({v,d+1});}}
  }
  printf("%s: %s  boxes examined %ld, accepted leaves %ld, max depth %d\n",name,fail?"FAILED":"VERIFIED",tot,acc,maxd);fflush(stdout);return !fail;}
int main(int argc,char**argv){fesetround(FE_UPWARD);HALF=mk(.5);for(int i=0;i<=4;i++)Q4[i]=mk(i*.25);
  // optional arguments: 12 integers (hundredths) lambda1..4 lambdac1..4 w1..4, used for mutation tests
  int L[4]={53,45,28,0},C[4]={41,45,28,0},W[4]={0,50,50,26};if(argc==13)for(int i=0;i<4;i++){L[i]=atoi(argv[1+i]);C[i]=atoi(argv[5+i]);W[i]=atoi(argv[9+i]);}for(int i=0;i<4;i++){lam[i]=rat(L[i],100);lamc[i]=rat(C[i],100);w[i]=rat(W[i],100);}
  bool a=run("(C) corner",okC,-0.75,1.5,-0.75,1.5);
  bool b=run("(S) side  ",okS,0,1,-0.75,1.5);
  puts(a&&b?"ALL VERIFIED":"NOT VERIFIED");return !(a&&b);}

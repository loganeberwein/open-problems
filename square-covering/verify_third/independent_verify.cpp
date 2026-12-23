// Independent check of (S) and (C') for theta in [0.06, pi/4]; written from the paper's formulas, not from verify_gadget.cpp.
// Rounding: every operation is widened outward with nextafter (no fesetround, so no compiler-flag dependence). Weights are x100 integers.
// Build: g++ -O2 -ffp-contract=off -fopenmp independent_verify.cpp -o iv    Run: ./iv 61   (or ./iv 21 to go down to theta ~ 0.0205)
// Success = "FAIL 0" on both lines.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdlib>
using namespace std;
struct I{double a,b;};
static inline double dn(double x){return nextafter(x,-INFINITY);} static inline double up(double x){return x==0?0:nextafter(x,INFINITY);}
I mk(double x){return {x,x};}
I operator+(I x,I y){return {dn(x.a+y.a),up(x.b+y.b)};}
I operator-(I x,I y){return {dn(x.a-y.b),nextafter(x.b-y.a,INFINITY)};}
I operator*(I x,I y){double p[4]={x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b};return {dn(*min_element(p,p+4)),up(*max_element(p,p+4))};}
I operator/(I x,I y){ if(y.a<=0)abort(); double p[4]={x.a/y.a,x.a/y.b,x.b/y.a,x.b/y.b};return {dn(*min_element(p,p+4)),up(*max_element(p,p+4))};}
I mx(I x,I y){return {max(x.a,y.a),max(x.b,y.b)};} I mn(I x,I y){return {min(x.a,y.a),min(x.b,y.b)};}
I sqp(I x){ double a=max(x.a,0.),b=max(x.b,0.); return {max(0.,dn(a*a)),up(b*b)};}
const double LA[3]={53,45,28}, LC[3]={41,45,28};
double seg(double lo,double hi,const double*L){ // upper bound of mass of (lo,hi)
  double r=0; for(int i=0;i<3;i++){double p=max(lo,i*.25),q=min(hi,(i+1)*.25); if(q>p) r=up(r+up(L[i]*up(q-p)));} return r;}
struct Sq{I L,c,s,m,mi,xl,b,Lc,Ls,Lcs;};
Sq make(double t,double X,double Y,I L){Sq q; I T=mk(t),o=mk(1); I d=o+T*T; q.c=(o-T*T)/d;q.s=(T+T)/d;q.m=q.s/q.c;q.mi=q.c/q.s;q.L=L;
 q.Lc=L*q.c;q.Ls=L*q.s;q.Lcs=q.Lc+q.Ls; I h=q.Lcs*mk(.5); q.xl=mk(X)-h;q.b=mk(Y)-h;return q;}
double vline(const Sq&q,int j,const double*W){I u=mk(j)-q.xl; I l=mx(q.Lc-u*q.mi,(u-q.Ls)*q.m),h=mn(q.Lc+u*q.m,q.Lcs-(u-q.Lc)*q.mi); double lo=(q.b+l).a,hi=(q.b+h).b; return hi>lo?seg(lo,hi,W):0;}
double hline(const Sq&q,int i,const double*W){I v=mk(i)-q.b; I l=mx(q.Ls-v*q.m,(v-q.Lc)*q.mi),h=mn(q.Ls+v*q.mi,q.Lcs-(v-q.Ls)*q.m); double lo=(q.xl+l).a,hi=(q.xl+h).b; return hi>lo?seg(lo,hi,W):0;}
I N(const Sq&q,I z){return (sqp(z)-sqp(z-q.Ls)-sqp(z-q.Lc)+sqp(z-q.Lcs))/(mk(2)*q.s*q.c);}
double rhs(const Sq&q,I b,double al){I r=mk(al)*N(q,mk(0)-b)+mk(26)*N(q,mk(1)-b)+mk(24)*N(q,mk(.75)-b)-mk(50)*N(q,mk(.25)-b);return r.a;}
bool ok(int md,double t,double X,double Y,double dt,double dX,double dY){
 double rho=up(up(sqrt(up(up(dX*dX)+up(dY*dY))))+dt); I Lp={up(1+2*rho),up(1+2*rho)},Lm={dn(1-2*rho),dn(1-2*rho)};
 Sq P=make(t,X,Y,Lp),M=make(t,X,Y,Lm);
 if(md==0){double T=0;for(int j=-3;j<=4;j++)T=up(T+vline(P,j,LA)); return T<=rhs(M,M.b,100);}
 double T1=0,T2=0;for(int j=0;j<=4;j++){T1=up(T1+vline(P,j,j?LA:LC));T2=up(T2+hline(P,j,j?LA:LC));}
 if(T1==0||T2==0)return true; if(P.b.a>=0&&P.xl.a>=0)return true;
 return up(T1+T2)<=dn(rhs(M,M.b,50)+rhs(M,M.xl,50));}
int main(int ac,char**av){setvbuf(stdout,0,_IOLBF,0); int t0=ac>1?atoi(av[1]):61; const int MAXD=60;
 for(int md=1;md>=0;md--){ long n=0,lf=0;int md_=0;long fail=0; int nx=md?36:16;double x0=md?-.75:0;
 int nt=(849-t0+1)/2;
 #pragma omp parallel for schedule(dynamic) reduction(+:n,lf,fail) reduction(max:md_)
 for(int it=0;it<nt;it++)for(int ix=0;ix<nx;ix++)for(int iy=0;iy<36;iy++){
  struct B{double t,X,Y,a,b,c;int d;}; vector<B> st; st.push_back({(t0+2*it+1)/2048.,x0+(2*ix+1)/32.,-.75+(2*iy+1)/32.,1/2048.,1/32.,1/32.,0});
  while(!st.empty()){B q=st.back();st.pop_back();n++;md_=max(md_,q.d); if(ok(md,q.t,q.X,q.Y,q.a,q.b,q.c)){lf++;continue;} if(q.d>=MAXD){fail++;continue;}
   B u=q,v=q;u.d=v.d=q.d+1; if(q.b>=q.a&&q.b>=q.c){u.b=v.b=q.b/2;u.X-=u.b;v.X+=u.b;} else if(q.c>=q.a){u.c=v.c=q.c/2;u.Y-=u.c;v.Y+=u.c;} else {u.a=v.a=q.a/2;u.t-=u.a;v.t+=u.a;}
   st.push_back(u);st.push_back(v);}}
 printf("%s t>=%d/2048: boxes %ld leaves %ld depth %d FAIL %ld\n",md?"C'":"S ",t0,n,lf,md_,fail);fflush(stdout);} }

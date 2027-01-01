// First-order static question for S(19)=4, small tilts.  Hole [1,3]^2 plus dips: at a corner shared by one inner square the two
// neighbouring sides sag linearly, tip (2+M,1-M) and (1-M,2+M) (and rotated by 180 degrees with N at the opposite corner).
// mode 1: 5 free squares, both corners shared.   mode 2: 4 free squares and two that touch x=4 at (4,j), y=4 at (j',4), dips at (0,0) only.
// usage: static2 mode M N seconds seed
#include <bits/stdc++.h>
using namespace std; typedef double D; typedef array<D,3> S; mt19937_64 R; D U(D a,D b){return a+(b-a)*(R()>>11)*0x1p-53;}
D def(const S&q,D X,D Y){D c=cos(q[2]),s=sin(q[2]),x=X-q[0],y=Y-q[1];return max(fabs(x*c+y*s),fabs(-x*s+y*c))-.5;}
int main(int ac,char**v){int mode=atoi(v[1]);D M=atof(v[2]),N=atof(v[3]),T=atof(v[4]);R.seed(atoi(v[5]));vector<array<D,2>>P;
 vector<D> g;for(int i=0;i<=16;i++)g.push_back(1+i/8.);D m=max(M,N);for(D k:{-3.,-2.,-1.5,-1.,-.5,-.25,.25,.5,1.,1.5,2.,3.})g.push_back(2+k*m);
 for(D k:{.25,.5,1.,2.}){g.push_back(1+k*m);g.push_back(3-k*m);}
 for(D x:g)for(D y:g)P.push_back({x,y});
 for(int k=1;k<=16;k++){D t=k/16.,x=1+t*(1+M),y=1-t*M;P.push_back({x,y});P.push_back({y,x});for(D z:{.5,1.}){P.push_back({x,1-(1-y)*z});P.push_back({1-(1-y)*z,x});}{D xx=2+t*.999,yy=1-t*M;P.push_back({xx,yy});P.push_back({yy,xx});}if(mode==1){D a=3-t*(1+N),b=3+t*N;P.push_back({a,b});P.push_back({b,a});}}
 int j=0,jj=0;D p=ac>6?atof(v[6]):0;auto cost=[&](vector<S>&C,D&mx){D t=0;mx=0;for(auto&p:P){D d=9;for(auto&q:C){d=min(d,def(q,p[0],p[1]));if(d<=0)break;}if(d>0){t+=d;mx=max(mx,d);}}
  if(mode==2){D a=max(0.,def(C[4],4-p,j)),b=max(0.,def(C[5],jj,4-p));t+=3*(a+b);mx=max(mx,max(a,b));}return t;};
 clock_t t0=clock();D best=9;vector<S>B;long st=0;int bj=0,bjj=0;map<int,int>H;
 while((clock()-t0)/(D)CLOCKS_PER_SEC<T){st++;int n=mode==1?5:6;j=1+R()%3;jj=1+R()%3;vector<S>C(n);D z=pow(10,-U(.3,2.5));for(auto&q:C)q={U(1,3),U(1,3),U(0,M_PI/2)};
  if(R()%4)for(int i=0;i<4;i++)C[i]={1.5+(i&1)+U(-z,z),1.5+(i>>1)+U(-z,z),U(-z,z)};
  if(mode==2){C[4]={3.5,(D)j,U(0,1.6)};C[5]={(D)jj,3.5,U(0,1.6)};}
  D x,f=cost(C,x),s=.3;int bad=0;for(int it=0;it<20000&&f>0;it++){auto E=C;int i=R()%n;D h=s*pow(U(0,1),2);for(int k=0;k<3;k++)E[i][k]+=U(-h,h);if(R()%4==0){int l=R()%n;for(int k=0;k<3;k++)E[l][k]+=U(-h,h);}
   D e=cost(E,x);if(e<f){f=e;C=E;bad=0;}else if(++bad>150){s*=.7;bad=0;if(s<1e-6)break;}}
  cost(C,x);H[(int)(x/m*20)]++;if(x<best){best=x;B=C;bj=j;bjj=jj;}}
 printf("mode %d M %.4f N %.4f starts %ld best miss/max(M,N) %.4f j %d %d\n",mode,M,N,st,best/m,bj,bjj);for(auto&q:B)printf("   %.5f %.5f %.5f\n",q[0],q[1],q[2]);}

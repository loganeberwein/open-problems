// structured cover search. s N L mode d seconds seed [initfile sigma]
// mode 0 none,1 C2 (d centred squares: 0/1),2 diagonal mirror (d squares on the diagonal, tilt 0 or 45),3 vertical mirror (d on axis),4 C4 (d centred), 5 C2+diagonal(no init; d on diag incl centre)
#include <bits/stdc++.h>
using namespace std;typedef vector<double> V;
static int N,mode,dg;static double L;static mt19937_64 g;static double U(){return uniform_real_distribution<double>(0,1)(g);}static double Z(){return normal_distribution<double>()(g);}
// parameterisation: free squares (x,y,th) then special squares; expand to N with jacobian maps
struct Sq{double x,y,t;int p;double a,b,c,d;double st;}; // x=a*X+b*Y , y=c*X+d*Y (coords relative to centre), t=st*T+const ; p=param base (-1 fixed)
static int nf;static vector<int> spt; // type of special tilt
static void expand(const V&z,vector<Sq>&S){S.clear();auto add=[&](int i,double a,double b,double c,double d,double st,double off){double X=z[3*i],Y=z[3*i+1],T=z[3*i+2];S.push_back({a*X+b*Y,c*X+d*Y,st*T+off,3*i,a,b,c,d,st});};
  for(int i=0;i<nf;i++){add(i,1,0,0,1,1,0);if(mode==1||mode==4||mode==5)add(i,-1,0,0,-1,1,0);if(mode==4){add(i,0,-1,1,0,1,0);add(i,0,1,-1,0,1,0);}if(mode==2||mode==5)add(i,0,1,1,0,-1,0);if(mode==5)add(i,0,-1,-1,0,-1,0);if(mode==3)add(i,-1,0,0,1,-1,0);}
  int k=0;for(int j=0;j<(int)spt.size();j++,k++){int i=nf+j;double off=spt[j]*M_PI/4;
    if(mode==1||mode==4)add(i,0,0,0,0,1,0);else if(mode==2)add(i,.5,.5,.5,.5,0,off);else if(mode==3)add(i,0,0,0,1,0,off);
    else if(mode==5){if(spt[j]>=2)add(i,0,0,0,0,0,(spt[j]-2)*M_PI/4);else{add(i,.5,.5,.5,.5,0,off);add(i,-.5,-.5,-.5,-.5,0,off);}}}}
static vector<Sq> S;static V X,Y;static void grid(int n){X.clear();Y.clear();double h=L/(n-1);for(int i=0;i<n;i++)for(int j=0;j<n;j++){double x=-L/2+i*h,y=-L/2+j*h;
   if((mode==1||mode==4||mode==5)&&(y<-1e-9))continue;if(mode==4&&x<-1e-9)continue;if((mode==2||mode==5)&&y>x+1e-9&&mode==2)continue;if(mode==3&&x<-1e-9)continue;X.push_back(x);Y.push_back(y);}}
static double fg(const V&z,double mg,V*G,double*mx=nullptr){expand(z,S);int n=S.size();static double c[64],s[64];for(int i=0;i<n;i++){c[i]=cos(S[i].t);s[i]=sin(S[i].t);}
  if(G)G->assign(z.size(),0);double f=0,m=-9;for(size_t k=0;k<X.size();k++){double x=X[k],y=Y[k],b=9;int bi=0;for(int i=0;i<n;i++){double dx=x-S[i].x,dy=y-S[i].y;double q=max(fabs(c[i]*dx+s[i]*dy),fabs(c[i]*dy-s[i]*dx));if(q<b){b=q;bi=i;}}
    b-=.5;m=max(m,b);double w=b+mg;if(w<=0)continue;f+=w*w;if(!G)continue;w*=2;auto&q=S[bi];double dx=x-q.x,dy=y-q.y,u=c[bi]*dx+s[bi]*dy,v=c[bi]*dy-s[bi]*dx,gx,gy,gt;
    if(fabs(u)>fabs(v)){double e=u>0?1:-1;gx=-e*c[bi];gy=-e*s[bi];gt=e*v;}else{double e=v>0?1:-1;gx=e*s[bi];gy=-e*c[bi];gt=-e*u;}
    (*G)[q.p]+=w*(gx*q.a+gy*q.c);(*G)[q.p+1]+=w*(gx*q.b+gy*q.d);(*G)[q.p+2]+=w*gt*q.st;}
  if(mx)*mx=m;return f;}
static double lbfgs(V&z,double mg,int it){int n=z.size(),M=8;V G,G2,d(n);vector<V> s,y;V r;double f=fg(z,mg,&G);for(int k=0;k<it&&f>1e-12;k++){d=G;int m=s.size();V al(m);for(int i=m-1;i>=0;i--){double sy=inner_product(s[i].begin(),s[i].end(),y[i].begin(),0.);al[i]=inner_product(s[i].begin(),s[i].end(),d.begin(),0.)/sy;for(int j=0;j<n;j++)d[j]-=al[i]*y[i][j];}
    if(m){double sy=inner_product(s[m-1].begin(),s[m-1].end(),y[m-1].begin(),0.),yy=inner_product(y[m-1].begin(),y[m-1].end(),y[m-1].begin(),0.);for(auto&v:d)v*=sy/yy;}else{double q=0;for(double v:d)q+=v*v;q=sqrt(q);for(auto&v:d)v*=.02/max(q,1e-9);}
    for(int i=0;i<m;i++){double sy=inner_product(s[i].begin(),s[i].end(),y[i].begin(),0.),be=inner_product(y[i].begin(),y[i].end(),d.begin(),0.)/sy;for(int j=0;j<n;j++)d[j]+=(al[i]-be)*s[i][j];}
    double gd=inner_product(G.begin(),G.end(),d.begin(),0.);if(gd<=0){s.clear();y.clear();continue;}double md=0;for(double v:d)md=max(md,fabs(v));double st=min(1.,.15/max(md,1e-12));V z2(n);double f2=0;int ls=0;for(;ls<12;ls++){for(int j=0;j<n;j++)z2[j]=z[j]-st*d[j];f2=fg(z2,mg,&G2);if(f2<f-1e-4*st*gd)break;st*=.4;}
    if(ls==12){if(s.empty())break;s.clear();y.clear();continue;}V ds(n),dy(n);double sy=0;for(int j=0;j<n;j++){ds[j]=z2[j]-z[j];dy[j]=G2[j]-G[j];sy+=ds[j]*dy[j];}if(sy>1e-14){s.push_back(ds);y.push_back(dy);if((int)s.size()>M){s.erase(s.begin());y.erase(y.begin());}}
    double df=f-f2;z=z2;G=G2;f=f2;if(df<1e-9*f+1e-15)break;}return f;}
static double side(const V&z){double m;fg(z,0,nullptr,&m);return L/(1+2*m);}
static double THR=0;
int main(int ac,char**av){N=atoi(av[1]);L=atof(av[2]);mode=atoi(av[3]);dg=atoi(av[4]);double sec=atof(av[5]);g.seed(atoi(av[6]));int mul=mode==0?1:mode==4||mode==5?4:2;
  V init;double sig=0;THR=atof(getenv("THR")?getenv("THR"):"9");if(ac>7){ifstream f(av[7]);double v;while(f>>v)init.push_back(v);sig=atof(av[8]);}
  double best=0;int bax=0;V bz;clock_t t0=clock();ll:;long st=0;static int RG=0;(void)RG;map<int,int> hist;vector<int> bs;
  while((clock()-t0)/(double)CLOCKS_PER_SEC<sec){st++;spt.clear();
    if(mode==5){// N=4nf+2a+b ; dg = number of squares on the diagonal including centre
      int a=dg/2;for(int i=0;i<a;i++)spt.push_back(U()<.5);if(dg&1)spt.push_back(2+(U()<.5));nf=(N-dg)/4;}
    else{for(int i=0;i<dg;i++)spt.push_back(mode==1||mode==4?0:(int)(U()<.35));nf=(N-dg)/mul;}
    V z(3*(nf+spt.size()));if(init.size()){z=init;for(size_t i=0;i<z.size();i++)z[i]+=sig*Z();
        if(U()<.7){int k=1+g()%3;while(k--){int i=g()%nf;z[3*i]=(U()-.5)*L;z[3*i+1]=(U()-.5)*L;z[3*i+2]=U()*1.57;}}}
    else for(size_t i=0;i<z.size()/3;i++){z[3*i]=(U()-.5)*(L-.4);z[3*i+1]=(U()-.5)*(L-.4);z[3*i+2]=U()<.45?.03*Z():U()*1.5708;if(mode==4&&(int)i<nf){z[3*i]=fabs(z[3*i]);z[3*i+1]=fabs(z[3*i+1]);}}
    int nr=0;if(getenv("RING")){vector<array<double,2>> R;for(double a:{-1.5,-.5,.5,1.5})for(double b2:{-1.5,-.5,.5,1.5})if(max(fabs(a),fabs(b2))>1)R.push_back({a,b2});
      double sg=pow(10,-2+1.3*U()),e=(L-4)*.5*U();vector<array<double,2>> F,Dg;
      for(auto&p:R){double a=p[0],c=p[1];if(mode==0)F.push_back(p);else if(mode==1){if(c>0)F.push_back(p);}else if(mode==3){if(a>0)F.push_back(p);}else if(mode==2){if(a>c)F.push_back(p);else if(a==c)Dg.push_back(p);}}
      nr=min((int)F.size(),nf);for(int i=0;i<nr;i++){z[3*i]=F[i][0]*(1+e/1.5)+sg*Z()*.5;z[3*i+1]=F[i][1]*(1+e/1.5)+sg*Z()*.5;z[3*i+2]=sg*Z();}
      for(int i=nr;i<nf;i++){z[3*i]=(U()-.5)*2;z[3*i+1]=(U()-.5)*2;z[3*i+2]=U()*1.5708;}
      for(size_t i=nf;i<z.size()/3;i++){z[3*i]=(U()-.5)*2;z[3*i+1]=(U()-.5)*2;}
      if(mode==2)for(size_t k=0;k<Dg.size()&&nf+k<z.size()/3;k++){spt[k]=0;z[3*(nf+k)]=Dg[k][0]*(1+e/1.5);z[3*(nf+k)+1]=Dg[k][1]*(1+e/1.5);}}
    grid(23);lbfgs(z,0,120);double cur=1e9;
    // basin hopping
    grid(35);V b=z;cur=lbfgs(b,.0,150);for(int h=0;h<25;h++){V w=b;if(U()<.5){int i=nr?nr+g()%(w.size()/3-nr):g()%(w.size()/3);double LL=nr?2.2:L;w[3*i]=(U()-.5)*LL;w[3*i+1]=(U()-.5)*LL;w[3*i+2]=U()<.4?0:U()*1.57;}else for(auto&v:w)v+=.05*Z();double f=lbfgs(w,.0,120);if(f<cur){cur=f;b=w;h=max(h-6,-1);}if(cur<1e-9)break;}
    grid(61);lbfgs(b,.0,300);for(double mg:{.004,.002,.001})lbfgs(b,mg,200);double q0;fg(b,0,nullptr,&q0);double sd=L/(1+2*q0);
    if(sd>THR){grid(121);V HX,HY;V GX=X,GY=Y;double L0=L;for(int r=0;r<14;r++){X=GX;Y=GY;X.insert(X.end(),HX.begin(),HX.end());Y.insert(Y.end(),HY.begin(),HY.end());
        // minimise the maximum: raise margin until residual appears
        fg(b,0,nullptr,&q0);for(double mg:{max(0.,-q0)+.0015,max(0.,-q0)+.0005,-q0+.0002})lbfgs(b,mg,250);
        grid(601);double m9;fg(b,0,nullptr,&m9);vector<array<double,3>> c;expand(b,S);for(size_t k=0;k<X.size();k++){double bb=9;for(auto&q:S){double dx=X[k]-q.x,dy=Y[k]-q.y,cc=cos(q.t),ss=sin(q.t);bb=min(bb,max(fabs(cc*dx+ss*dy),fabs(cc*dy-ss*dx))-.5);}if(bb>m9-.0015)c.push_back({-bb,X[k],Y[k]});}
        sort(c.begin(),c.end());for(size_t k=0;k<c.size()&&k<400;k++){HX.push_back(c[k][1]);HY.push_back(c[k][2]);}sd=L/(1+2*m9);}}
hist[(int)floor(sd*200)]++;
    expand(b,S);int ax=0;for(auto&q:S){double t=fmod(fabs(q.t),M_PI/2);if(t<.012||t>M_PI/2-.012)ax++;}double key=sd;if(sd<=4.0005&&ax>N*.62)key=sd-1;
    if(sd>4.0003&&N==19){printf("*** COVER? %.5f ax %d\n",sd,ax);fflush(stdout);}
    if(key>best){best=key;bz=b;bs=spt;bax=ax;}}
  printf("N %d L %.3f mode %d d %d starts %ld best non-grid side %.5f (axis-parallel %d)  top bins:",N,L,mode,dg,st,best,bax);int c=0;for(auto it=hist.rbegin();it!=hist.rend()&&c<4;++it,++c)printf(" %.3f:%d",it->first/200.,it->second);puts("");
  spt=bs;expand(bz,S);char fn[99];sprintf(fn,"best_%d_%d_%d_%s.txt",N,mode,dg,av[6]);ofstream o(fn);o.precision(12);o<<best<<"\n";for(auto&q:S)o<<q.x<<" "<<q.y<<" "<<q.t<<"\n";}

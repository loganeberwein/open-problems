// first-meeting toggle for k walkers (k=lam.size()), test injectivity odd->even
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int n,K; V lam, word; 
struct Conf{unsigned t; array<int,3> x; bool operator<(const Conf&o)const{return tie(t,x)<tie(o.t,o.x);}};
V permOf(unsigned t){V w(n);for(int r=0;r<n;r++){int p=r;for(size_t k=0;k<word.size();k++)if(t>>k&1){if(p==word[k])p++;else if(p==word[k]+1)p--;}w[r]=p;}return w;}
// sigma: x_i --lam_i--> x_sigma(i); valid if covers all
int typ(const V&w,const array<int,3>&x,array<int,3>&sg){ // returns sign or 0
  static int seen[16]; memset(seen,0,sizeof seen);
  for(int i=0;i<K;i++){int p=x[i];for(int s=0;s<lam[i];s++){if(seen[p]++)return 0;p=w[p];}int f=-1;for(int j=0;j<K;j++)if(x[j]==p)f=j;if(f<0)return 0;sg[i]=f;}
  int inv=0;for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)inv+=sg[i]>sg[j];return inv%2?-1:1;}
int L;
bool step(unsigned t,array<int,3>&x,int k,int&a,int&b){ // returns meeting
  int r=word[k];int lo=-1,hi=-1;for(int i=0;i<K;i++){if(x[i]==r)lo=i;if(x[i]==r+1)hi=i;}
  if(lo>=0&&hi>=0){a=lo;b=hi;return true;}
  if(t>>k&1){if(lo>=0)x[lo]++;if(hi>=0)x[hi]--;}return false;}
// returns false if no meeting in 2 n^2 copies
bool toggle(Conf c,Conf&o,int&T){array<int,3>x=c.x;int a,b;for(T=0;T<L*400;T++){if(step(c.t,x,T%L,a,b)){int k=T%L;o.t=c.t^(1u<<k);
   auto y=x; swap(y[a],y[b]); // entering positions at T unchanged; go back under new t
   for(int s=T-1;s>=0;s--){int q=s%L;if(o.t>>q&1)for(int i=0;i<K;i++){if(y[i]==word[q])y[i]++;else if(y[i]==word[q]+1)y[i]--;}}
   o.x=y;return true;}}return false;}
int main(int ac,char**av){ n=atoi(av[1]);L=atoi(av[2]);int trials=atoi(av[3]);int seed=atoi(av[4]);for(int i=5;i<ac;i++)lam.push_back(atoi(av[i]));K=lam.size();mt19937 g(seed);
 long bad=0,badtype=0,tot=0,negw=0;int shown=0;
 for(int tr=0;tr<trials;tr++){word.resize(L);for(int&z:word)z=g()%(n-1);
  long plus=0,minus=0,uninj=0,bt=0;map<Conf,int> img;
  for(unsigned t=0;t<(1u<<L);t++){V w=permOf(t);
   array<int,3>x{0,0,0},sg;int M=1;for(int i=0;i<K;i++)M*=n;
   for(int m=0;m<M;m++){int q=m;for(int i=0;i<K;i++){x[i]=q%n;q/=n;}int s=typ(w,x,sg);if(!s)continue;if(s>0){plus++;continue;}minus++;Conf c{t,x},o;o.x={0,0,0};int T;
     if(!toggle(c,o,T)){puts("nomeet");continue;}V w2=permOf(o.t);array<int,3>s2;int ss=typ(w2,o.x,s2);if(ss<=0)bt++;if(img[o]++)uninj++;}}
  if(plus<minus)negw++;if(uninj)bad++;if(bt)badtype++;tot++;
  if((uninj||bt)&&shown++<3){printf("word ");for(int z:word)printf("%d",z+1);printf(" plus %ld minus %ld collisions %ld badtype %ld\n",plus,minus,uninj,bt);}}
 printf("n=%d L=%d words %ld with collisions %ld, badtype %ld, negative %ld\n",n,L,tot,bad,badtype,negw);}

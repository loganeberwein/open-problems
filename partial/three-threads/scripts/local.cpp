// tests for lambda=(a,b^m): (i) gaps with |u-v|>=1 have length <= (a+b-gcd)L ; (ii) after a right toggle from |u-v|>=1, new meetings t in (l,T) satisfy t<=T-aL ; (iii) gaps shorter than b copies are unchanged ; (iv) right toggles change u by 1, fix v (gap>bL)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
static mt19937_64 g; int K,n,L; int lam[8]; int wd[64];
int main(int ac,char**av){g.seed(atoll(av[1]));double sec=atof(av[2]);K=ac-3;n=0;for(int i=0;i<K;i++)n+=lam[i]=atoi(av[3+i]);int a=lam[0],b=lam[1];
 ll tests=0,odd=0,e1=0,e2=0,e3=0,e4=0,longg=0;double mx=0,far=0;clock_t c0=clock();
 while((clock()-c0)<sec*CLOCKS_PER_SEC){L=n+g()%(2*n);if(L>50)L=50;for(int i=0;i<L;i++)wd[i]=g()%(n-1);
  for(int rep=0;rep<60;rep++){u64 t=g()&((1ULL<<L)-1);int w[24];for(int r=0;r<n;r++){int p=r;for(int k=0;k<L;k++)if(t>>k&1){if(p==wd[k])p++;else if(p==wd[k]+1)p--;}w[r]=p;}
   int ord[8];for(int i=0;i<K;i++)ord[i]=i;for(int i=K-1;i>0;i--)swap(ord[i],ord[g()%(i+1)]);unsigned vis=0;int x[8],en[8];bool ok=true;int i=0;
   while(i<K){int p=g()%n;while(vis>>p&1)p=(p+1)%n;int st=p;do{if(i>=K){ok=false;break;}int q=ord[i++];x[q]=p;for(int j=0;j<lam[q];j++){if(vis>>p&1){ok=false;break;}vis|=1u<<p;p=w[p];}en[q]=p;}while(ok&&p!=st);if(!ok)break;}
   if(!ok)continue;int s0=-1,sg[8];for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(x[j]==en[i])sg[i]=j;s0=sg[0];
   auto meet=[&](int r,int&A,int&B){A=B=-1;for(int i=0;i<K;i++){if(x[i]==r)A=i;if(x[i]==r+1)B=i;}return A>=0&&B>=0;};
   auto mv=[&](int r){for(int i=0;i<K;i++){if(x[i]==r)x[i]++;else if(x[i]==r+1)x[i]--;}};
   auto rank=[&](int q){int c=0;for(int i=0;i<K;i++)c+=x[i]<x[q];return c;};
   int k=0,A,B;bool f=false;for(ll T=0;T<(ll)L*300;T++){if(meet(wd[k],A,B)){f=true;break;}if(t>>k&1)mv(wd[k]);if(++k==L)k=0;}if(!f)continue;
   for(int gp=0;gp<5;gp++){int sv[8],svk=k;memcpy(sv,x,sizeof x);int u=rank(0),v=rank(s0);meet(wd[k],A,B);int A0=A,B0=B;
     auto left=[&](){ll d=0;do{d++;k=k?k-1:L-1;if(t>>k&1)mv(wd[k]);}while(!meet(wd[k],A,B));return d;};
     ll d=left();k=svk;memcpy(x,sv,sizeof x);t^=1ULL<<k;swap(x[A0],x[B0]);int s1=s0==A0?B0:s0==B0?A0:s0;int u2=rank(0),v2=rank(s1);ll d2=left();t^=1ULL<<svk;k=svk;memcpy(x,sv,sizeof x);tests++;
     int G=__gcd(a,b);
     if(u!=v){odd++;mx=max(mx,double(d)/L);if(d>(ll)(a+b-G)*L)e1++;if(d2<d&&d2<(ll)a*L)e2++;if(d2<d)far=max(far,double(d2)/L);}
     if(d<(ll)b*L&&d2!=d)e3++;
     if(d>(ll)b*L){longg++;if(v2!=v||abs(u2-u)!=1)e4++;}
     do{if(t>>k&1)mv(wd[k]);if(++k==L)k=0;}while(!meet(wd[k],A,B));}}}
 for(int i=0;i<K;i++)printf("%d ",lam[i]);printf("| gaps %lld (u!=v: %lld, longer than b: %lld) max odd gap %.2f cap %d | violations: cap %lld localization %lld short %lld rank %lld\n",tests,odd,longg,mx,a+b-__gcd(a,b),e1,e2,e3,e4);}

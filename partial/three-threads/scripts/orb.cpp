// orbits of the total involutions rho (right end) and lambda (left end) on (config,gap); drift per orbit
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef unsigned long u64;
int n,K,L; V lam,word; const int MK=8;
typedef array<signed char,MK> P;
struct C{unsigned t;P x;}; // x = positions just before step 'time' (time tracked separately)
u64 key(const C&c,int k){u64 q=c.t;for(int i=0;i<K;i++)q=q*8+c.x[i];return q*32+k;}
inline void mv(P&x,int r){for(int i=0;i<K;i++){if(x[i]==r)x[i]++;else if(x[i]==r+1)x[i]--;}}
inline bool meet(const P&x,int r,int&a,int&b){a=b=-1;for(int i=0;i<K;i++){if(x[i]==r)a=i;if(x[i]==r+1)b=i;}return a>=0&&b>=0;}
// state for an even config: at right end r (time r, x entering). toggles there -> odd, scan left to l1, toggle -> even, scan right to r1.
int main(int ac,char**av){L=atoi(av[1]);long trials=atol(av[2]);mt19937 g(atoi(av[3]));for(int i=4;i<ac;i++)lam.push_back(atoi(av[i]));K=lam.size();n=accumulate(lam.begin(),lam.end(),0);assert(n<=8);
 const char*W=getenv("W");bool all=getenv("ALL");if(all){trials=1;for(int i=0;i<L;i++)trials*=n-1;}bool verb=getenv("VERB");
 long orbs=0,negorb=0,zero=0,maxd=0,mism=0,totphi=0,negphi=0,nonmono=0,nm=0;map<long,long> dist;
 for(long tr=0;tr<trials;tr++){word.assign(L,0);long q0=tr;for(int i=0;i<L;i++){word[i]=W?W[i]-49:all?q0%(n-1):g()%(n-1);q0/=(n-1);}
  long odd=0,even=0,sumd=0,freeE=0;unordered_set<u64> seen;
  int per=1;for(int s=1;s<=n;s++)per=lcm(per,s);long lim=(long)L*per;
  for(unsigned t=0;t<(1u<<L);t++){V w(n);for(int r=0;r<n;r++){int p=r;for(int k=0;k<L;k++)if(t>>k&1){if(p==word[k])p++;else if(p==word[k]+1)p--;}w[r]=p;}
   V x(K);function<void(int,unsigned)> rec;P px;px.fill(-9);vector<P> evens;
   // choose starts recursively
   function<void(int,unsigned,V&)> go=[&](int i,unsigned vis,V&en){if(i==K){int sg[MK];unsigned st=0;for(int j=0;j<K;j++)st|=1u<<px[j];for(int j=0;j<K;j++){if(!(st>>en[j]&1))return;for(int k=0;k<K;k++)if(px[k]==en[j])sg[j]=k;}int inv=0;for(int a=0;a<K;a++)for(int b=a+1;b<K;b++)inv+=sg[a]>sg[b];if(inv&1)odd++;else{even++;evens.push_back(px);}return;}
     for(int s=0;s<n;s++){if(vis>>s&1)continue;unsigned v=vis;int p=s;bool ok=true;for(int j=0;j<lam[i];j++){if(v>>p&1){ok=false;break;}v|=1u<<p;p=w[p];}if(!ok)continue;px[i]=s;en[i]=p;go(i+1,v,en);}};
   V en(K);go(0,0,en);
   for(auto&e:evens){C c{t,e};long T=0;int a,b;bool f=false;for(;T<lim;T++){int k=T%L;if(meet(c.x,word[k],a,b)){f=true;break;}if(c.t>>k&1)mv(c.x,word[k]);}
     if(!f){freeE++;continue;}
     int k=T%L;if(seen.count(key(c,k)))continue;
     C s=c;int k0=k;long tm=k,start=k;vector<long> rs,ls;
     do{seen.insert(key(c,k));rs.push_back(tm);
       // toggle at right end
       int r=word[k];meet(c.x,r,a,b);c.t^=1u<<k;swap(c.x[a],c.x[b]);
       do{tm--;k=k?k-1:L-1;if(c.t>>k&1)mv(c.x,word[k]);}while(!meet(c.x,word[k],a,b));
       ls.push_back(tm);c.t^=1u<<k;swap(c.x[a],c.x[b]);
       do{if(c.t>>k&1)mv(c.x,word[k]);tm++;k=k+1==L?0:k+1;}while(!meet(c.x,word[k],a,b));
     }while(!(k==k0&&c.t==s.t&&c.x==s.x));
     long d=(tm-start);if(d%L){puts("nonint");}d/=L;sumd+=d;orbs++;dist[d]++;if(d<0)negorb++;if(!d)zero++;bool mono=true;for(size_t i=1;i<rs.size();i++)if(rs[i]<rs[i-1])mono=false;if(!mono)nonmono++;
     if(verb&&!mono&&nm++<6){printf("d=%ld :",d);for(size_t i=0;i<rs.size();i++)printf(" r%.2f l%.2f",rs[i]*1.0/L,ls[i]*1.0/L);puts("");}
   }}
  long phi=even-odd;totphi+=phi;if(phi<0)negphi++;if(sumd+freeE!=phi)mism++;}
 for(int l:lam)printf("%d ",l);printf("| L=%d words %ld: orbits %ld NEGATIVE-DRIFT %ld zero %ld nonmonotone %ld | phi=free+drift mismatches %ld, negative phi %ld | drift dist:",L,trials,orbs,negorb,zero,nonmono,mism,negphi);for(auto&z:dist)printf(" %ld:%ld",z.first,z.second);puts("");}

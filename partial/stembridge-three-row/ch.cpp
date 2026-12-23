// R/L alternating-path matching. usage: ch L trials seed lam...   (env W = word)
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef unsigned long u64;
int n,K,L; V lam,word; const int MK=5;
struct C{unsigned t;array<signed char,MK>x;bool sg;};
u64 key(const C&c){u64 k=c.t;for(int i=0;i<K;i++)k=k*16+c.x[i];return k;}
void mv(array<signed char,MK>&x,int r){for(int i=0;i<K;i++){if(x[i]==r)x[i]++;else if(x[i]==r+1)x[i]--;}}
bool meet(const array<signed char,MK>&x,int r,int&a,int&b){a=b=-1;for(int i=0;i<K;i++){if(x[i]==r)a=i;if(x[i]==r+1)b=i;}return a>=0&&b>=0;}
bool tog(const C&c,bool back,int lim,C&o,int&T){auto x=c.x;int a,b;
 for(int i=0;i<lim;i++){T=back?-1-i:i;int k=((T%L)+L)%L,r=word[k];
  if(back&&(c.t>>k&1))mv(x,r);
  if(meet(x,r,a,b)){o=c;o.t^=1u<<k;swap(x[a],x[b]);
    if(back){for(int u=T;u<0;u++){int q=((u%L)+L)%L;if(o.t>>q&1)mv(x,word[q]);}}
    else for(int u=T-1;u>=0;u--){int q=u%L;if(o.t>>q&1)mv(x,word[q]);}
    o.x=x;o.sg=!c.sg;return true;}
  if(!back&&(c.t>>k&1))mv(x,r);}
 return false;}
int main(int ac,char**av){L=atoi(av[1]);long trials=atol(av[2]);mt19937 g(atoi(av[3]));for(int i=4;i<ac;i++)lam.push_back(atoi(av[i]));K=lam.size();n=accumulate(lam.begin(),lam.end(),0);
 const char*W=getenv("W");bool all=getenv("ALL");if(all){trials=1;for(int i=0;i<L;i++)trials*=n-1;}
 int per=1;for(int s=1;s<=n;s++)per=lcm(per,s);int lim=L*per;
 long wbad=0,odds=0,Rbad=0,oddodd=0,neg=0,maxlen=0,Lbad=0;int shown=0;map<int,long> lens;
 for(long tr=0;tr<trials;tr++){word.assign(L,0);long q0=tr;for(int i=0;i<L;i++){word[i]=W?W[i]-49:all?q0%(n-1):g()%(n-1);q0/=(n-1);}
  vector<C>U;unordered_map<u64,int>H;long odd=0,even=0;
  for(unsigned t=0;t<(1u<<L);t++){V w(n);for(int r=0;r<n;r++){int p=r;for(int k=0;k<L;k++)if(t>>k&1){if(p==word[k])p++;else if(p==word[k]+1)p--;}w[r]=p;}
   long M=1;for(int i=0;i<K;i++)M*=n;for(long m=0;m<M;m++){long q=m;C c;c.t=t;c.x.fill(-1);unsigned seen=0,st=0;bool ok=true;int sg[MK],en[MK];
     for(int i=0;i<K;i++){c.x[i]=q%n;q/=n;st|=1u<<c.x[i];}if(__builtin_popcount(st)<K)continue;
     for(int i=0;i<K&&ok;i++){int p=c.x[i];for(int s=0;s<lam[i];s++){if(seen>>p&1){ok=false;break;}seen|=1u<<p;p=w[p];}if(!(st>>p&1))ok=false;en[i]=p;}
     if(!ok)continue;for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(c.x[j]==en[i])sg[i]=j;int inv=0;for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)inv+=sg[i]>sg[j];c.sg=inv&1;(c.sg?odd:even)++;H[key(c)]=U.size();U.push_back(c);}}
  if(odd>even)neg++;int N=U.size();V p[2];
  for(int s=0;s<2;s++){p[s].assign(N,-1);V T(N,0),to(N,-1);for(int u=0;u<N;u++){C o;int t;if(tog(U[u],s,lim,o,t)){auto it=H.find(key(o));if(it==H.end()){puts("LOST");exit(1);}to[u]=it->second;T[u]=t;}}
   for(int u=0;u<N;u++)if(to[u]>=0&&T[to[u]]==T[u]){if(to[to[u]]!=u){puts("??");exit(1);}p[s][u]=to[u];}}
  long oo=0;for(int u=0;u<N;u++)if(U[u].sg&&p[0][u]<0){Rbad++;int c=u,s=1,len=0;while(p[s][c]>=0){c=p[s][c];s^=1;len++;}lens[len]++;if(U[c].sg)oo++;}
  odds+=odd;oddodd+=oo;if(oo){wbad++;if(shown++<3){for(int z:word)printf("%d",z+1);printf(" odd %ld even %ld odd-odd paths %ld\n",odd,even,oo);}}}
 for(int l:lam)printf("%d ",l);printf("| L=%d words %ld: odd configs %ld, right-bad %ld, FAIL(odd-odd) %ld in %ld words; negative %ld; path lengths:",L,trials,odds,Rbad,oddodd,wbad,neg);for(auto&z:lens)printf(" %d:%ld",z.first,z.second);puts("");}

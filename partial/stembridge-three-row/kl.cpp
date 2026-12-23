// phi^lambda(C'_w(1)) for all w in S_n via KL polynomials; >=0 for all w  ==> >=0 on every product of simple x_{i,i+1}
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int main(int ac,char**av){int n=atoi(av[1]);V p(n);iota(p.begin(),p.end(),0);vector<V> S;map<V,int> id;do{id[p]=S.size();S.push_back(p);}while(next_permutation(p.begin(),p.end()));int N=S.size();
 V len(N);vector<V> ls(n-1,V(N));for(int i=0;i<N;i++){for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)len[i]+=S[i][a]>S[i][b];}
 for(int s=0;s<n-1;s++)for(int i=0;i<N;i++){V q=S[i];swap(q[s],q[s+1]);ls[s][i]=id[q];} // right mult by s
 int D=n*(n-1)/4+1;typedef int T;V ord(N);iota(ord.begin(),ord.end(),0);stable_sort(ord.begin(),ord.end(),[&](int a,int b){return len[a]<len[b];});
 vector<vector<short>> P(N);vector<vector<pair<int,int>>> mu(N); // mu[w]: (z,mu(z,w)), z<w
 auto fin=[&](int w){for(int z=0;z<N;z++){int d=len[w]-len[z];if(d>0&&d%2){int c=(d-1)/2;if(c<D){int m=P[w][(size_t)z*D+c];if(m)mu[w].push_back({z,m});}}}};
 for(int w:ord){P[w].assign((size_t)N*D,0);if(!len[w]){P[w][(size_t)w*D]=1;continue;}
  int s=0;while(len[ls[s][w]]>len[w])s++;int v=ls[s][w];vector<T> R((size_t)N*(D+1),0);
  for(int x=0;x<N;x++){int xs=ls[s][x];bool up=len[xs]>len[x];// T_x T_s: P_{x,w}= q^{1-c}P_{xs,v}+q^cP_{x,v}, c=1 if xs<x
    int c=up?0:1;for(int k=0;k<D;k++){R[(size_t)x*(D+1)+k+1-c]+=P[v][(size_t)xs*D+k];R[(size_t)x*(D+1)+k+c]+=P[v][(size_t)x*D+k];}}
  for(auto&zm:mu[v]){int z=zm.first;if(len[ls[s][z]]>len[z])continue;int sh=(len[w]-len[z])/2;for(int x=0;x<N;x++)for(int k=0;k<D;k++)if(P[z][(size_t)x*D+k])R[(size_t)x*(D+1)+k+sh]-=zm.second*P[z][(size_t)x*D+k];}
  for(int x=0;x<N;x++)for(int k=0;k<=D;k++){int r=R[(size_t)x*(D+1)+k];if(k<D)P[w][(size_t)x*D+k]=r;else if(r){puts("deg");return 1;}}
  fin(w);}
 // characters
 vector<V> cyc(N);for(int i=0;i<N;i++){V seen(n);for(int a=0;a<n;a++)if(!seen[a]){int c=0,b=a;while(!seen[b])seen[b]=1,b=S[i][b],c++;cyc[i].push_back(c);}sort(cyc[i].rbegin(),cyc[i].rend());}
 for(int b=1;b<=n;b++)for(int c=1;c<=b;c++){int a=n-b-c;if(a<b)continue;
  auto T_=[&](V v){sort(v.rbegin(),v.rend());return v;};
  // augmented m~: sum over set partitions with moebius sign; <p_mu,m~> = coefficient: z_mu * coefficient of p_mu
  auto z=[&](const V&v){long r=1;map<int,int>m;for(int x:v){r*=x;m[x]++;}for(auto&k:m)for(int i=2;i<=k.second;i++)r*=i;return r;};
  map<V,long> co;V t1=T_({a,b,c});co[t1]+=1;co[T_({a+b,c})]-=1;co[T_({a+c,b})]-=1;co[T_({b+c,a})]-=1;co[V{n}]+=2;
  int sym=(a==b&&b==c)?6:(a==b||b==c)?2:1;long mn=1e18,neg=0,zero=0;V arg;
  for(int w=0;w<N;w++){long s=0;for(int x=0;x<N;x++){auto it=co.find(cyc[x]);if(it==co.end())continue;long q=0;for(int k=0;k<D;k++)q+=P[w][(size_t)x*D+k];s+=q*it->second*z(cyc[x]);}
   assert(s%sym==0);s/=sym;if(s<mn)mn=s;neg+=s<0;zero+=!s;}
  printf("n=%d lambda=(%d,%d,%d): %d KL elements, min %ld, negative %ld, zero %ld\n",n,a,b,c,N,mn,neg,zero);fflush(stdout);}
}

// Independent exhaustive check of the Erdos-Sos note, by subsets (no random orderings).
// stdin: graph6. argv[1] = max tree size K. All arithmetic exact in units of 1/n!.
// For a vertex v, X = V\{v}, N = n-1; D_v(T) = subsets Y of X that do NOT host (T,v).
// P(v fails) = sum_{Y in D} |Y|!(N-|Y|)!/n!.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll; typedef __int128 LL;
#define MT 400
int nt=0, kind[MT], A_[MT], B_[MT], sz[MT];     // 0 leaf, 1 plant(A), 2 glue(planted A, B)
int planted[MT]; int first[12], last[12];
// Canonical rooted trees: multiset of planted trees. glue(A planted, B any with first branch index >= A)
int lead[MT];
static void gen(int K){
  kind[0]=0; sz[0]=1; lead[0]=1<<30; nt=1; first[1]=0; last[1]=1;
  for(int k=2;k<=K;k++){ first[k]=nt;
    for(int t=first[k-1];t<last[k-1];t++){kind[nt]=1;A_[nt]=t;sz[nt]=k;lead[nt]=nt;nt++;}
    int endp=nt;(void)endp;
    for(int a=2;a<k;a++) for(int p=first[a];p<last[a];p++) if(kind[p]==1)
      for(int q=first[k+1-a];q<last[k+1-a];q++) if(lead[q]>=p){kind[nt]=2;A_[nt]=p;B_[nt]=q;sz[nt]=k;lead[nt]=p;nt++;}
    last[k]=nt; }
}
static unsigned char host[MT][10][1<<10];
int main(int c,char**v){
  int K=atoi(v[1]); gen(K); int cnt[12]={0}; for(int t=0;t<nt;t++)cnt[sz[t]]++;
  fprintf(stderr,"rooted trees by size:"); for(int k=1;k<=K;k++)fprintf(stderr," %d",cnt[k]); fprintf(stderr,"\n");
  char s[128]; ll F[14]; F[0]=1; for(int i=1;i<14;i++)F[i]=F[i-1]*i;
  ll ng=0,nW=0,nG=0,nP=0,nL=0,eqW=0,strict=0,nRS=0,bad=0,nES=0;
  while(fgets(s,128,stdin)){
    int n=s[0]-63, adj[10]={0},b=0; ng++;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++) if(((s[1+b/6]-63)>>(5-b%6))&1){adj[i]|=1<<j;adj[j]|=1<<i;}
    int full=(1<<n)-1,N=n-1,e2=0,d[10]; for(int i=0;i<n;i++){d[i]=__builtin_popcount(adj[i]);e2+=d[i];}
    static ll H[MT][10]; static ll Q[MT];
    for(int t=0;t<nt;t++){ Q[t]=0; ll RS=0; int contains=0;
      for(int x=0;x<n;x++){ ll h=0;
        for(int Y=0;Y<=full;Y++){ if(Y>>x&1)continue; int ok=0;
          if(kind[t]==0)ok=1;
          else if(kind[t]==1){ for(int m=Y&adj[x];m;m&=m-1){int u=__builtin_ctz(m); if(host[A_[t]][u][Y^(1<<u)]){ok=1;break;}} }
          else for(int Z=Y;;Z=(Z-1)&Y){ if(host[A_[t]][x][Z]&&host[B_[t]][x][Y^Z]){ok=1;break;} if(!Z)break; }
          host[t][x][Y]=ok; contains|=ok;
          if(!ok){int y=__builtin_popcount(Y); h+=F[y]*F[N-y];
            // RS count: neighbours w not in Y, placed immediately after Y : contributes |Y|!(N-1-|Y|)!
            if(y<N) RS+=n*0+F[y]*F[N-1-y]*__builtin_popcount(adj[x]&~Y); }
        }
        H[t][x]=h; Q[t]+=(d[x]+1)*h; }          // H in units 1/n!, so Q in units 1/n!
      // Claim W: Q <= (k-1) n
      nW++; ll rhs=(ll)(sz[t]-1)*n*F[n]; if(Q[t]>rhs){bad++;printf("W FAIL %s",s);} eqW+=(Q[t]==rhs);
      // Riordan-Scott Thm 7 form: sum_v sum_{w~v} P(i_w<=h_v) <= (k-1)n ; P in units 1/N!, -> compare RS*n <= Q
      nRS++; if((LL)RS*n>Q[t]){bad++;printf("W=>RS FAIL %s",s);} strict+=((LL)RS*n<Q[t]);
      // theorem itself
      nES++; if(!contains && e2>(sz[t]-2)*n){bad++;printf("ES FAIL %s",s);}
      if(kind[t]==2) for(int x=0;x<n;x++){nG++; if(H[t][x]>H[A_[t]][x]+H[B_[t]][x]){bad++;printf("G FAIL %s",s);}}
      if(kind[t]==1){ nP++; if(Q[t]>Q[A_[t]]+n*F[n]){bad++;printf("P FAIL %s",s);}
        // L_u <= R_u for every u: L_u=(sum_{v~u}(d_v+1) sum_{Z not ready, v notin Z} 1/((|Z&N(v)|+1)C(N,z+1)))/n  [scaled by 2520*n!]
        for(int u=0;u<n;u++){ LL L=0; for(int m=adj[u];m;m&=m-1){int w=__builtin_ctz(m);
            for(int Z=0;Z<=full;Z++) if(!(Z>>u&1)&&!(Z>>w&1)&&!host[A_[t]][u][Z]){int z=__builtin_popcount(Z);
              int q=__builtin_popcount(Z&adj[w]); L+=(LL)(d[w]+1)*(2520/(q+1))*F[z+1]*F[N-z-1]; } }
          nL++; if(L>(LL)2520*(d[u]+1)*H[A_[t]][u]){bad++;printf("L FAIL %s",s);} } }
    } }
  printf("graphs %lld  W %lld (equality %lld)  RS-from-W %lld (W strictly stronger in %lld)  gluing %lld  planting %lld  per-vertex L<=R %lld  theorem %lld  VIOLATIONS %lld\n",ng,nW,eqW,nRS,strict,nG,nP,nL,nES,bad);
}

#include <math.h>
#include <stdlib.h>
#include <string.h>
typedef long double LD;
static unsigned long long st;static double rnd(){st^=st<<13;st^=st>>7;st^=st<<17;return (st>>11)*(1.0/9007199254740992.0);}
static int inv(int m,LD*B,LD*R){ /* R=B^-1 */
  LD M[12][24];for(int i=0;i<m;i++)for(int j=0;j<m;j++){M[i][j]=B[i*m+j];M[i][m+j]=i==j;}
  for(int i=0;i<m;i++){int p=i;for(int k=i+1;k<m;k++)if(fabsl(M[k][i])>fabsl(M[p][i]))p=k;if(M[p][i]==0)return 0;
    if(p!=i)for(int j=0;j<2*m;j++){LD t=M[i][j];M[i][j]=M[p][j];M[p][j]=t;}
    LD d=M[i][i];for(int j=0;j<2*m;j++)M[i][j]/=d;
    for(int k=0;k<m;k++)if(k!=i){LD f=M[k][i];if(f!=0)for(int j=i;j<2*m;j++)M[k][j]-=f*M[i][j];}}
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)R[i*m+j]=M[i][m+j];return 1;}
/* A: nT blocks, each N columns x m rows (column major per term) */
int improve(int m,int N,int nT,const LD*A,int*S,int steps,unsigned long long seed,double maxsec,int*out){
  st=seed*2654435761ULL+88172645463325252ULL;float*sc=malloc(sizeof(float)*m*N);double*w=malloc(sizeof(double)*nT);int*tabu=calloc(N,sizeof(int));int best=-1;const LD eps=-1e-16L;
  for(int t=0;t<nT;t++)w[t]=1;
  LD*AL=malloc(sizeof(LD)*nT*m);LD*RI=malloc(sizeof(LD)*nT*m*m);
  for(int s=1;s<=steps;s++){
    int now=0;unsigned char bad[256];
    for(int t=0;t<nT;t++){LD B[144];for(int i=0;i<m;i++)for(int j=0;j<m;j++)B[i*m+j]=A[((size_t)t*N+S[j])*m+i];
      if(!inv(m,B,RI+t*m*m)){goto end;}int ok=1;for(int i=0;i<m;i++){LD a=0;for(int j=0;j<m;j++)a+=RI[t*m*m+i*m+j];AL[t*m+i]=a;if(a<eps)ok=0;}
      bad[t]=!ok;now+=ok;}
    if(now>best){best=now;memcpy(out,S,sizeof(int)*m);if(now==nT)break;}
    for(int t=0;t<nT;t++)if(bad[t])w[t]+=1.0;
    memset(sc,0,sizeof(float)*m*N);
    for(int t=0;t<nT;t++){const LD*R=RI+t*m*m,*al=AL+t*m;
      for(int j=0;j<N;j++){if(tabu[j]>s)continue;const LD*c=A+((size_t)t*N+j)*m;LD u[12];
        for(int i=0;i<m;i++){LD x=0;for(int k=0;k<m;k++)x+=R[i*m+k]*c[k];u[i]=x;}
        for(int i=0;i<m;i++){if(u[i]==0)continue;LD r=al[i]/u[i];if(!(r>=eps))continue;int ok=1;for(int k=0;k<m;k++)if(k!=i&&al[k]-u[k]*r<eps){ok=0;break;}if(ok)sc[i*N+j]+=w[t];}}}
    double bv=-1;int bi=0,bj=0;
    for(int k=0;k<m;k++)tabu[S[k]]=tabu[S[k]]>s?tabu[S[k]]:0;
    for(int i=0;i<m;i++)for(int j=0;j<N;j++){int in=0;for(int k=0;k<m;k++)if(S[k]==j)in=1;if(in||tabu[j]>s)continue;double v=sc[i*N+j]+rnd()*.5;if(v>bv){bv=v;bi=i;bj=j;}}
    if(bv<0)break;tabu[S[bi]]=s+8;S[bi]=bj;}
end:free(sc);free(w);free(tabu);free(AL);free(RI);return best;}

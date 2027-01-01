// up to K equitable colourings of H-z found by randomized backtracking, own class tried first
#include <stdint.h>
static uint32_t A[32];static int n,r,z,K,cnt,ord[32],sz[4],own_[32],col[32],m;static uint32_t cls[4];static int*out;static long nodes,lim;static uint64_t s=88172645463325252ULL;
static uint64_t rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static int rec(int i){if(++nodes>lim)return 1;if(i==m){for(int v=0;v<n;v++)out[cnt*32+v]=v==z?-1:col[v];return 1;}
 int b=-1,bo=99;for(int j=i;j<m;j++){int v=ord[j],o=0;for(int c=0;c<4;c++)o+=sz[c]<r&&!(cls[c]&A[v]);if(o<bo){bo=o;b=j;if(!o)return 0;}}
 int v=ord[b];ord[b]=ord[i];ord[i]=v;int p[4]={0,1,2,3};for(int j=3;j;j--){int k=rn()%(j+1),t=p[j];p[j]=p[k];p[k]=t;}
 for(int j=0;j<4;j++)if(p[j]==own_[v]&&rn()%4){int t=p[0];p[0]=p[j];p[j]=t;break;}
 for(int j=0;j<4;j++){int c=p[j];if(sz[c]<r&&!(cls[c]&A[v])){cls[c]|=1u<<v;sz[c]++;col[v]=c;if(rec(i+1))return 1;cls[c]&=~(1u<<v);sz[c]--;}}
 return 0;}
int find(int n_,int r_,uint32_t*a,int*o,uint32_t Z,int per,int*res){n=n_;r=r_;cnt=0;out=res;for(int v=0;v<n;v++){A[v]=a[v];own_[v]=o[v];}
 int exact=1;for(z=0;z<n;z++)if(Z>>z&1)for(int t=0;t<per;t++){m=0;for(int v=0;v<n;v++)if(v!=z)ord[m++]=v;for(int j=m-1;j;j--){int k=rn()%(j+1),q=ord[j];ord[j]=ord[k];ord[k]=q;}
  for(int c=0;c<4;c++){sz[c]=0;cls[c]=0;}nodes=0;lim=1L<<40;if(rec(0)){res[cnt*32+31]=z;cnt++;}else break;}
 return cnt;}

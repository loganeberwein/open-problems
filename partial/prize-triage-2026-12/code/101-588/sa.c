// Simulated annealing: n points in [0,N)^2, no 5 collinear (hard), maximize # lines with exactly 4 points.
// usage: sa N n iters seed T0 T1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int N, D;
static int *dirid;        // (dx+N-1)*(2N-1)+(dy+N-1) -> canonical direction id
static int ndir;
static int *cnt, *touched;
static unsigned long long rs;
static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int gcd(int a,int b){a=abs(a);b=abs(b);while(b){int t=a%b;a=b;b=t;}return a;}
static int *px,*py,n; static char *in; static int *pos; // pos index list
// compute for point (x,y), over current set excluding itself: returns via out: d4 change if adding, bad5 change
// before adding: groups g -> line has g points(+0). after: g+1.
static void eval_add(int x,int y,int *dL4,int *dB5){
  int nt=0; int W=2*N-1;
  for(int i=0;i<n;i++){ int dx=px[i]-x, dy=py[i]-y; if(!dx&&!dy) continue;
    int id=dirid[(dx+N-1)*W+(dy+N-1)]; if(cnt[id]++==0) touched[nt++]=id; }
  int d4=0,b5=0;
  for(int t=0;t<nt;t++){int g=cnt[touched[t]]; cnt[touched[t]]=0;
    // line before had g points (only if g>=2 it counted as a line of g points); after g+1
    d4 += (g+1==4) - (g==4);
    b5 += (g+1>=5) - (g>=5);
  }
  *dL4=d4;*dB5=b5;
}
int main(int argc,char**argv){
  N=atoi(argv[1]); int target=atoi(argv[2]); long iters=atol(argv[3]); rs=atoll(argv[4])*2654435761ULL+88172645463325252ULL;
  double T0=atof(argv[5]),T1=atof(argv[6]);
  int W=2*N-1; dirid=malloc(sizeof(int)*W*W); ndir=0;
  int *canon=malloc(sizeof(int)*W*W); memset(canon,-1,sizeof(int)*W*W);
  for(int dx=-(N-1);dx<N;dx++)for(int dy=-(N-1);dy<N;dy++){ if(!dx&&!dy){dirid[(dx+N-1)*W+dy+N-1]=0;continue;}
    int g=gcd(dx,dy); int a=dx/g,b=dy/g; if(a<0||(a==0&&b<0)){a=-a;b=-b;}
    int k=(a+N-1)*W+(b+N-1); if(canon[k]<0) canon[k]=ndir++; dirid[(dx+N-1)*W+dy+N-1]=canon[k]; }
  ndir++; cnt=calloc(ndir+1,sizeof(int)); touched=malloc(sizeof(int)*(target+5));
  px=malloc(sizeof(int)*(target+2));py=malloc(sizeof(int)*(target+2)); in=calloc(N*N,1);
  n=0; int L4=0;
  // greedy init: add random points that keep constraint
  int tries=0;
  while(n<target && tries<1000000){tries++; int x=rnd()%N,y=rnd()%N; if(in[x*N+y])continue; int d4,b5; eval_add(x,y,&d4,&b5); if(b5>0)continue; px[n]=x;py[n]=y;n++;in[x*N+y]=1;L4+=d4;}
  if(n<target){printf("init fail n=%d\n",n);return 1;}
  int best=L4; int *bx=malloc(sizeof(int)*n),*by=malloc(sizeof(int)*n); memcpy(bx,px,sizeof(int)*n);memcpy(by,py,sizeof(int)*n);
  for(long it=0;it<iters;it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    int q=rnd()%n; int ox=px[q],oy=py[q];
    int nx=rnd()%N, ny=rnd()%N; if(rnd()%2){ // local move
      nx=ox+(int)(rnd()%5)-2; ny=oy+(int)(rnd()%5)-2; if(nx<0||ny<0||nx>=N||ny>=N) continue; }
    if(in[nx*N+ny]) continue;
    // remove q
    px[q]=px[n-1];py[q]=py[n-1];n--; in[ox*N+oy]=0;
    int r4,rb; eval_add(ox,oy,&r4,&rb); // adding back change; removal = -that
    int dRem=-r4;
    int a4,ab; eval_add(nx,ny,&a4,&ab);
    // careful: removal then addition independent since evaluating add on the reduced set
    if(ab>0){ px[n]=ox;py[n]=oy;n++;in[ox*N+oy]=1; // restore (swap order irrelevant)
      continue;}
    int delta=dRem+a4;
    if(delta>=0 || exp(delta/T) > (rnd()%1000000)/1e6){
      px[n]=nx;py[n]=ny;n++;in[nx*N+ny]=1; L4+=delta;
      if(L4>best){best=L4;memcpy(bx,px,sizeof(int)*n);memcpy(by,py,sizeof(int)*n);}
    } else { px[n]=ox;py[n]=oy;n++;in[ox*N+oy]=1; }
  }
  printf("%d %d %d %.5f\n",target,N,best,(double)best/((double)target*target));
  printf("PTS");for(int i=0;i<target;i++)printf(" %d,%d",bx[i],by[i]);printf("\n");
  return 0;
}

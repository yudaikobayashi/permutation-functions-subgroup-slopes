// independent exhaustive search: exact cover by MRV backtracking with counters (no dancing links)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <windows.h>
using namespace std;
int p,k,e,nd; vector<int> D; // slopes in C u {0}; index nd-1 = infinity
vector<int> blocked, cnt, covered, f; long long nsol=0,naff=0,nodes=0; FILE*out;
inline int lineid(int s,int x,int y){ // s<nd-1: slope D[s], intercept y-cx ; s=nd-1: vertical x
  if(s==nd-1) return s*p+x; return s*p+(((y-(long long)D[s]*x)%p)+p)%p; }
vector<vector<int>> ptsOn; // line -> points
void place(int pt,int d){ int x=pt/p,y=pt%p;
  for(int s=0;s<nd;s++){int L=lineid(s,x,y); covered[L]+=d;
    for(int q:ptsOn[L]){ if(d>0){ if(blocked[q]++==0){int qx=q/p,qy=q%p; for(int t=0;t<nd;t++) cnt[lineid(t,qx,qy)]--; } }
      else { if(--blocked[q]==0){int qx=q/p,qy=q%p; for(int t=0;t<nd;t++) cnt[lineid(t,qx,qy)]++; } } } } }
void rec(int placed){ nodes++;
  if(placed==p){ nsol++; bool aff=true; for(int x=0;x<p;x++) if(f[x]!=(int)((long long)f[1]*x%p)) aff=false; if(aff)naff++;
    for(int x=0;x<p;x++) fprintf(out,"%d ",f[x]); fprintf(out,"\n"); return; }
  int best=-1,bc=1<<30; for(int L=0;L<nd*p;L++) if(!covered[L]&&cnt[L]<bc){bc=cnt[L];best=L;if(bc==0)return;}
  vector<int> cand; for(int q:ptsOn[best]) if(!blocked[q]) cand.push_back(q);
  for(int q:cand){ f[q/p]=q%p; place(q,1); rec(placed+1); place(q,-1); } }
int main(int argc,char**argv){ SetPriorityClass(GetCurrentProcess(),IDLE_PRIORITY_CLASS);
  p=atoi(argv[1]);k=atoi(argv[2]);e=(p-1)/k; out=fopen(argv[3],"w");
  vector<int> isC(p,0); for(int t=1;t<p;t++){long long v=1;for(int i=0;i<k;i++)v=v*t%p; isC[v]=1;}
  for(int c=1;c<p;c++) if(isC[c]) D.push_back(c); D.push_back(0); nd=D.size()+1;
  if((int)D.size()!=e+1){printf("bad\n");return 1;}
  ptsOn.assign(nd*p,{}); for(int x=0;x<p;x++)for(int y=0;y<p;y++)for(int s=0;s<nd;s++) ptsOn[lineid(s,x,y)].push_back(x*p+y);
  // coset reps of non-C cosets
  vector<int> cls(p,-1); int nc=0; vector<int> reps; for(int a=1;a<p;a++) if(cls[a]<0){ for(int c=1;c<p;c++) if(isC[c]) cls[(long long)a*c%p]=nc; if(!isC[a]) reps.push_back(a); nc++; }
  for(int lam:reps){ blocked.assign(p*p,0); cnt.assign(nd*p,p); covered.assign(nd*p,0); f.assign(p,-1);
    f[0]=0; place(0,1); f[1]=lam; if(blocked[1*p+lam]){printf("?\n");continue;} place(1*p+lam,1); rec(2); }
  printf("p=%d k=%d solutions=%lld affine=%lld nodes=%lld\n",p,k,nsol,naff,nodes); }

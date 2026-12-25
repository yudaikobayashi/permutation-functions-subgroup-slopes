// Independent exhaustive search (exact cover / dancing links).
// Find all p-point sets G in AG(2,p) with (0,0),(1,lam) in G such that every line with
// direction in C u {0,inf} (C = index-k subgroup) contains exactly one point of G.
// Usage: dlx_search p k [maxnodes [first]]
//   maxnodes < 0: no limit.  A 4th argument makes the search stop at the first non-affine solution.
// Output: for each representative lam of the k-1 cosets of C other than C, the number of solutions
// with f(0)=0, f(1)=lam.  Only affine solutions exist iff TOTAL solutions = linear = k-1.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstring>
using namespace std;
typedef long long ll;
int p,k,e; vector<int> dirs; // slopes in C u {0}; "inf" handled as vertical lines
int ncol; vector<int> L,R,U,D,Cc,S,rowOf;
ll nodes=0,maxnodes=-1; bool aborted=false, stopfirst=false;
vector<int> sol; ll nsol=0,nlin=0; vector<vector<int>> nonlin;
int colid(int d,int x,int y){ // d index 0..e+1 ; last index = vertical
    if(d==(int)dirs.size()) return d*p+x;
    int c=dirs[d]; return d*p+(((y-(ll)c*x)%p)+p)%p;
}
void cover(int c){L[R[c]]=L[c];R[L[c]]=R[c];for(int i=D[c];i!=c;i=D[i])for(int j=R[i];j!=i;j=R[j]){U[D[j]]=U[j];D[U[j]]=D[j];S[Cc[j]]--;}}
void uncover(int c){for(int i=U[c];i!=c;i=U[i])for(int j=L[i];j!=i;j=L[j]){S[Cc[j]]++;U[D[j]]=j;D[U[j]]=j;}L[R[c]]=c;R[L[c]]=c;}
void rec(){
    if(aborted) return;
    if(R[0]==0){
        nsol++; vector<int> f(p,-1);
        for(int r:sol) f[r/p]=r%p;
        bool lin=true; int lam=((f[1]-f[0])%p+p)%p;
        for(int x=0;x<p;x++) if(f[x]!=(f[0]+(ll)lam*x)%p){lin=false;break;}
        if(lin) nlin++; else { if(nonlin.size()<5) nonlin.push_back(f); if(stopfirst) aborted=true; }
        return;
    }
    if(maxnodes>=0 && nodes>maxnodes){aborted=true;return;}
    nodes++;
    int c=R[0];
    for(int j=R[0];j!=0;j=R[j]) if(S[j]<S[c]) c=j;
    if(S[c]==0) return;
    cover(c);
    for(int i=D[c];i!=c;i=D[i]){
        sol.push_back(rowOf[i]);
        for(int j=R[i];j!=i;j=R[j]) cover(Cc[j]);
        rec();
        for(int j=L[i];j!=i;j=L[j]) uncover(Cc[j]);
        sol.pop_back();
    }
    uncover(c);
}
int rowfirst[200*200];
void build(){
    int nd=dirs.size()+1; ncol=nd*p; int n=1+ncol+p*p*nd;
    L.assign(n,0);R.assign(n,0);U.assign(n,0);D.assign(n,0);Cc.assign(n,0);S.assign(ncol+1,0);rowOf.assign(n,0);
    for(int i=0;i<=ncol;i++){L[i]=i-1;R[i]=i+1;U[i]=D[i]=i;Cc[i]=i;}
    L[0]=ncol;R[ncol]=0;
    int idx=ncol+1;
    for(int x=0;x<p;x++)for(int y=0;y<p;y++){
        int first=idx; rowfirst[x*p+y]=first;
        for(int d=0;d<nd;d++){
            int c=colid(d,x,y)+1;
            Cc[idx]=c;rowOf[idx]=x*p+y;U[idx]=U[c];D[idx]=c;D[U[c]]=idx;U[c]=idx;S[c]++;
            if(idx==first){L[idx]=R[idx]=idx;}else{L[idx]=idx-1;R[idx]=first;R[idx-1]=idx;L[first]=idx;}
            idx++;
        }
    }
}
void choose(int x,int y){int i=rowfirst[x*p+y];cover(Cc[i]);for(int j=R[i];j!=i;j=R[j])cover(Cc[j]);sol.push_back(x*p+y);}
int main(int argc,char**argv){
    p=atoi(argv[1]);k=atoi(argv[2]); if(argc>3) maxnodes=atoll(argv[3]); if(argc>4) stopfirst=true;
    e=(p-1)/k; int g=0;
    for(int c=2;c<p&&!g;c++){ll x=1;bool ok=true;for(int i=1;i<p-1;i++){x=x*c%p;if(x==1){ok=false;break;}}if(ok)g=c;}
    vector<int> cls(p,-1); {ll x=1;for(int i=0;i<p-1;i++){cls[x]=i%k;x=x*g%p;}}
    dirs.push_back(0); for(int c=1;c<p;c++) if(cls[c]==0) dirs.push_back(c);
    ll tsol=0,tlin=0,tnodes=0; bool anyabort=false;
    for(int t=1;t<k;t++){ // lam = representative of coset t (f -> gamma f, gamma in C, is a symmetry)
        int lam=1; for(int i=0;i<t;i++) lam=(ll)lam*g%p;
        if(stopfirst && !nonlin.empty()) break;
        build(); sol.clear(); nsol=nlin=0; nodes=0; aborted=false;
        choose(0,0); choose(1,lam);
        rec();
        printf("p=%d k=%d lam=%d: solutions=%lld linear=%lld nodes=%lld%s\n",p,k,lam,nsol,nlin,nodes,aborted?" ABORTED":"");
        fflush(stdout);
        tsol+=nsol;tlin+=nlin;tnodes+=nodes;anyabort|=aborted;
    }
    printf("TOTAL p=%d k=%d: solutions=%lld linear=%lld nonlinear=%lld nodes=%lld%s\n",p,k,tsol,tlin,tsol-tlin,tnodes,anyabort?" (ABORTED, incomplete)":"");
    for(auto&f:nonlin){printf("nonlinear f:");for(int x=0;x<p;x++)printf(" %d",f[x]);printf("\n");}
    return 0;
}

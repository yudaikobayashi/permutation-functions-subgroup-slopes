# T1 check (index 4): Moebius rho with rho(C u {0,inf}) inside a proper subgroup G of F_p^* (index 2 or 3).
# rho(inf)=1 normalisation is forced in the proof (rho = mu^{-1}, mu(1)=inf), so rho(x)=(x+beta)/(x+delta).
import sys
def primroot(p):
    for g in range(2,p):
        x=1;ok=True
        for i in range(1,p-1):
            x=x*g%p
            if x==1: ok=False;break
        if ok: return g
def run(p):
    g=primroot(p); e=(p-1)//4
    lg=[0]*p; x=1
    for i in range(p-1):
        lg[x]=i; x=x*g%p
    C=[pow(g,4*i,p) for i in range(e)]
    inv=[0]+[pow(a,p-2,p) for a in range(1,p)]
    n=0
    idxs=[2]+([3] if (p-1)%3==0 else [])
    for delta in range(1,p):
        if (-delta)%p in C: continue
        for beta in range(1,p):
            if beta==delta or (-beta)%p in C: continue
            V=[beta*inv[delta]%p]+[(c+beta)*inv[(c+delta)%p]%p for c in C]
            for d in idxs:
                if all(lg[v]%d==0 for v in V): n+=1
    return n
for p in range(int(sys.argv[1]),int(sys.argv[2])+1):
    if p%4==1 and all(p%d for d in range(2,int(p**.5)+1)):
        print(p,run(p),flush=True)

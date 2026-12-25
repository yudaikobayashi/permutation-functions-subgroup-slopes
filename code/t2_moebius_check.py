# T2 check (index 4): is there a Moebius map tau with tau(C u {0,inf}) inside F_p^*,
# and a coset kappa of C, such that tau(s)*tau(s') not in kappa for all distinct s,s' in C u {0,inf}?
# Normalisation: tau(x) = (x+beta)/(x+delta)  (scaling tau by a changes kappa by a^2; x -> c x, c in C, changes beta,delta by C)
# We do NOT use the normalisation of delta, to keep the check simple: all beta, delta.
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
    found=[]
    for delta in range(1,p):
        if (-delta)%p in C: continue          # pole in C
        dens=[inv[(c+delta)%p] for c in C]
        for beta in range(1,p):
            if beta==delta: continue
            if (-beta)%p in C: continue       # zero in C
            V=[1, beta*inv[delta]%p]+[(c+beta)*d%p for c,d in zip(C,dens)]
            cls=[lg[v]%4 for v in V]
            cnt=[cls.count(i) for i in range(4)]
            for k in range(4):
                ok=True
                for i in range(4):
                    if cnt[i]==0: continue
                    j=(k-i)%4
                    if j==i:
                        if cnt[i]>=2: ok=False;break
                    elif cnt[j]>0: ok=False;break
                if ok: found.append((beta,delta,k,cnt))
    return found
for p in range(int(sys.argv[1]),int(sys.argv[2])+1):
    if p%4==1 and all(p%d for d in range(2,int(p**.5)+1)):
        f=run(p)
        print(p,len(f),f[:3],flush=True)

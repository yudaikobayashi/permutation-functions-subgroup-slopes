import numpy as np, math, ctypes, sys
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
def primroot(p):
    for g in range(2,p):
        if len({pow(g,i,p) for i in range(p-1)})==p-1: return g
def run(p):
    g=primroot(p); lg=np.full(p,-1,dtype=np.int64); v=1
    for i in range(p-1): lg[v]=i; v=v*g%p
    inv=np.array([0]+[pow(a,-1,p) for a in range(1,p)],dtype=np.int64)
    e=(p-1)//4; C=np.array(sorted({pow(t,4,p) for t in range(1,p)}),dtype=np.int64)
    # tau(z)=(al z+be)/(z+de), all al,be,de with al*de!=be  (gamma=1; gamma=0 has tau(inf)=inf, excluded)
    al,be,de=np.meshgrid(np.arange(p),np.arange(p),np.arange(p),indexing='ij')
    al=al.ravel();be=be.ravel();de=de.ravel()
    ok=((al*de-be)%p!=0)&(al!=0)   # tau(inf)=al must be in F_p^*
    ok&=(be!=0)&(de!=0)            # tau(0)=be/de in F_p^*
    cnt=np.zeros((4,al.size),dtype=np.int64)
    vals=[al.copy(), be*inv[de]%p]
    for c in C:
        den=(c+de)%p; num=(al*c+be)%p
        ok&=(den!=0)&(num!=0)
        vals.append(num*inv[den]%p)
    for vv in vals:
        cl=lg[vv]%4
        for i in range(4): cnt[i]+= (cl==i)&(vv!=0)
    # T2 condition: exists delta: for i!=j with cnt>0: i+j!=delta ; cnt[i]>=2 -> 2i!=delta
    found=np.zeros(al.size,dtype=bool); nfound_norm=0
    for d in range(4):
        good=ok.copy()
        for i in range(4):
            for j in range(i,4):
                if (i+j)%4==d:
                    if i==j: good&=(cnt[i]<=1)
                    else: good&=~((cnt[i]>0)&(cnt[j]>0))
        found|=good; nfound_norm+=int((good&(al==1)).sum())
    # T1 last step: rho(C u {0,inf}) inside subgroup of index 2 or 3
    t1=0
    for d in (2,3):
        if (p-1)%d: continue
        g1=ok.copy()
        for vv in vals: g1&=(lg[vv]%d==0)
        t1+=int(g1.sum())
    print(p,'e',e,'T2 tau count (all PGL)',int(found.sum()),'normalized (tau(inf)=1, pairs tau,kappa)',nfound_norm,'T1 rho count',t1,flush=True)
for p in [13,17,29,37,41,53,61,73,89,97,101,109,113]: run(p)

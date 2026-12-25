import math, random, cmath, ctypes, itertools
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
random.seed(1)
def primroot(p):
    for g in range(2,p):
        if len({pow(g,i,p) for i in range(p-1)})==p-1: return g
def setup(p):
    g=primroot(p); lg=[None]*p; v=1
    for i in range(p-1): lg[v]=i; v=v*g%p
    return lg
# C: Lemma L, N_sigma bound, exhaustive over PGL(2,p) type (iii)
for p,k in [(13,3),(13,4),(31,5),(37,4),(41,5),(61,5),(61,6),(73,8),(43,7),(29,2),(37,2)]:
    lg=setup(p); e=(p-1)//k; inC=[False]+[lg[c]%k==0 for c in range(1,p)]
    Cl=[c for c in range(1,p) if inC[c]]
    mx=0
    mats=[(a1,a2,1,a4) for a1 in range(p) for a2 in range(p) for a4 in range(p)]+[(a1,a2,0,1) for a1 in range(1,p) for a2 in range(p)]
    for a1,a2,a3,a4 in mats:
        if (a1*a4-a2*a3)%p==0: continue
        if a2==0 and a3==0: continue
        if a1==0 and a4==0: continue
        n=0
        for c in Cl:
            den=(a3*c+a4)%p
            if den and inC[(a1*c+a2)*pow(den,-1,p)%p]: n+=1
        mx=max(mx,n)
    bound=(1/k)*((p-1)+(k-1)*2*k*math.sqrt(p))/k
    print('L',p,k,'max N_sigma',mx,'bound',round(bound,2),'trivial',e); assert mx<=bound+1e-9

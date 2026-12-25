import math, random, cmath, ctypes, itertools
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
random.seed(2)
def primroot(p):
    for g in range(2,p):
        if len({pow(g,i,p) for i in range(p-1)})==p-1: return g
def logs(p):
    g=primroot(p); lg=[None]*p; v=1
    for i in range(p-1): lg[v]=i; v=v*g%p
    return lg
# Lemma H: exhaustive over D=1.. (few), all P,P'
for p,k in [(13,2),(13,3),(13,4),(13,6),(19,3),(19,6),(31,3),(31,5),(31,6),(37,4),(37,6),(41,8),(43,6)]:
    lg=logs(p); inv=[0]+[pow(a,-1,p) for a in range(1,p)]
    inC=[False]+[lg[c]%k==0 for c in range(1,p)]
    viol_w=0; maxgood=0; maxbadratio=0; nbad_unexpected=0; nexp_notlarge=0
    for D in ([1,primroot(p)] if p<40 else [primroot(p)]):
        W={}
        for a in range(p):
            for b in range(p):
                if a*b%p==D or (a==0 and b==0): continue
                s=0
                for u in range(1,p):
                    den=(D-b*u)%p
                    if den and u!=a and inC[u*(u-a)*inv[den]%p]: s|=1<<u
                W[(b,a)]=s
                w=bin(s).count('1')
                if not ((p-3)/k-2*math.sqrt(p)<=w<=(p-1)/k+2*math.sqrt(p)): viol_w+=1
        I1=(p-1)/k**2+(k*k-1)/k**2*4*math.sqrt(p)
        keys=list(W)
        for P in keys:
            b,a=P
            for Q in keys:
                b2,a2=Q
                if a==a2 or b==b2: continue
                n=bin(W[P]&W[Q]).count('1')
                caseA=(a*b2%p==D and a2*b%p==D and k%2==0)
                caseB=(a==0 and b2==0 and a2*b%p==D and k%3==0)
                caseC=(a2==0 and b==0 and a*b2%p==D and k%3==0)
                if caseA or caseB or caseC: 
                    pass
                else:
                    maxgood=max(maxgood,n)
                    if n>I1+1e-9: nbad_unexpected+=1
    print('H',p,k,'viol_w',viol_w,'max good inter',maxgood,'bound',round(I1,2),'exceed',nbad_unexpected)

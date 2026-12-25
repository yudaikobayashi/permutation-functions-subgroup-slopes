import math, random, cmath, ctypes, itertools
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
random.seed(3)
def primroot(p):
    for g in range(2,p):
        if len({pow(g,i,p) for i in range(p-1)})==p-1: return g
def logs(p):
    g=primroot(p); lg=[None]*p; v=1
    for i in range(p-1): lg[v]=i; v=v*g%p
    return lg
# ---- Lemma H sharp test: individual sums over non-bad pairs
for p,k in [(61,2),(61,3),(61,4),(61,6),(73,4),(97,6),(101,5)]:
    lg=logs(p); inv=[0]+[pow(a,-1,p) for a in range(1,p)]; D=primroot(p)
    z=[cmath.exp(2j*math.pi*t/k) for t in range(k)]
    def Rlog(b,a):  # log of R_P(u) or None
        out=[None]*p
        for u in range(1,p):
            den=(D-b*u)%p
            if den and u!=a: out[u]=lg[u*(u-a)*inv[den]%p]
        return out
    pts=[(b,a) for a in range(p) for b in range(p) if a*b%p!=D and (a,b)!=(0,0)]
    def test(P,Q):
        (b,a),(b2,a2)=P,Q
        if a==a2 or b==b2: return None
        bad=(a*b2%p==D and a2*b%p==D) or (a==0 and b2==0 and a2*b%p==D) or (a2==0 and b==0 and a*b2%p==D)
        r1,r2=Rlog(b,a),Rlog(b2,a2); m=0
        for i in range(k):
            for j in range(k):
                if i==j==0: continue
                s=sum(z[(i*r1[u]+j*r2[u])%k] for u in range(1,p) if r1[u] is not None and r2[u] is not None)
                m=max(m,abs(s))
        return bad,m
    mg=0;mb=0
    special=[]
    for (b,a) in random.sample(pts,40):
        # near-degenerate partners
        cands=[]
        if a: cands+=[(D*inv[a]%p,y) for y in random.sample(range(p),3)]
        if b: cands+=[(x,D*inv[b]%p) for x in random.sample(range(p),3)]
        if a and b: cands.append((D*inv[a]%p,D*inv[b]%p))
        cands+=[(0,y) for y in random.sample(range(1,p),2)]+[(x,0) for x in random.sample(range(1,p),2)]
        cands+=random.sample(pts,3)
        for Q in cands:
            if Q not in pts: continue
            r=test((b,a),Q)
            if r is None: continue
            if r[0]: mb=max(mb,r[1])
            else: mg=max(mg,r[1])
    for a in random.sample(range(1,p),5):   # a=0 type points
        for b in random.sample(range(1,p),3):
            for Q in [(0,D*inv[b]%p),(0,a),(b,a)]:
                if Q in pts:
                    r=test((b,0),Q)
                    if r:
                        if r[0]: mb=max(mb,r[1])
                        else: mg=max(mg,r[1])
    print('Hsharp',p,k,'max nonbad sum',round(mg,2),'bound 4sqrt(p)',round(4*math.sqrt(p),2),'max bad sum',round(mb,2))
    assert mg<=4*math.sqrt(p)+1e-6
# ---- Lemma X: character sums along curves
def curve_pts(F,p): return [(x,y) for x in range(p) for y in range(p) if F(x,y)%p==0]
curves=[('y-x^2',lambda x,y:y-x*x,2,1,0),('y^2-x^3-x-1',lambda x,y:y*y-x**3-x-1,3,2,1),
        ('x^2y+y^2+x+1... (2,2)',lambda x,y:x*x*y+y*y+x+1,2,2,None),('y-x^3-2x',lambda x,y:y-x**3-2*x,3,1,0),
        ('xy^2-x^2-1 (2,2)',lambda x,y:x*y*y-x*x-1,2,2,None)]
for p,k in [(61,3),(61,4),(73,6),(101,5)]:
    lg=logs(p); z=[cmath.exp(2j*math.pi*t/k) for t in range(k)]
    for name,F,al,be,g in curves:
        pts=curve_pts(F,p)
        # crude smoothness check of affine curve over F_p points
        def dx(x,y): return (F(x+1,y)-F(x-1,y))  # not exact derivative; skip
        byy={}
        for (x,y) in pts: byy.setdefault(y,[]).append(x)
        c2=2*al*be*math.sqrt(p)+al+be
        mg=0;mx_excl=0;cnt=0
        sample=random.sample(pts,min(len(pts),25))
        for P in sample:
            for Q in sample:
                if P[0]==Q[0] or P[1]==Q[1]: continue
                best=0
                for j in range(1,k):
                    s=0
                    for (x,y) in pts:
                        a1=(y-P[1])%p; a2=(x-Q[0])%p; b1=(x-P[0])%p; b2=(y-Q[1])%p
                        if a1 and a2 and b1 and b2:
                            s+=z[j*(lg[a1]+lg[a2]-lg[b1]-lg[b2])%k]
                    best=max(best,abs(s))
                others=[x for x in byy[P[1]] if x!=P[0]]
                # provably good if alpha>=3, or alpha==2 and other root != x_Q (other root may be irrational -> good)
                provgood = (al>=3) or not (len(others)==1 and others[0]==Q[0])
                if provgood: mg=max(mg,best)
                else: mx_excl=max(mx_excl,best)
                cnt+=1
        print('X',p,k,name,'#pts',len(pts),'pairs',cnt,'max good',round(mg,2),'c2',round(c2,2),'max excluded',round(mx_excl,2))

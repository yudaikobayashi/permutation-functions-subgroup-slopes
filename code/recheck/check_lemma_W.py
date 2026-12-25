import random, math, cmath, ctypes
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
random.seed(7)
def primroot(p):
    for g in range(2,p):
        if len({pow(g,i,p) for i in range(p-1)})==p-1: return g
worst=0; n=0; degen=0
for p in [29,37,41,61,73,97,101]:
    g=primroot(p); lg=[None]*p; v=1
    for i in range(p-1): lg[v]=i; v=v*g%p
    nonres=g
    for m in [d for d in range(2,13) if (p-1)%d==0]:
        for trial in range(300):
            # R = c * prod (t-r_i)^{e_i} * prod (t^2 - nonres*s_j^2 ...)^{f_j}: rational roots and conjugate pairs of quadratic roots
            nr=random.randint(0,4); nq=random.randint(0,2)
            roots=random.sample(range(p),nr); er=[random.choice([-3,-2,-1,1,2,3,m,-m,2*m]) for _ in roots]
            quads=[]; 
            for _ in range(nq):
                a=random.randrange(p); b=random.randrange(1,p)   # (t-a)^2 - nonres*b^2 irreducible, roots a +- b sqrt(nonres)
                if (a,b) not in [(q[0],q[1]) for q in quads] and (a,p-b) not in [(q[0],q[1]) for q in quads]: quads.append((a,b,random.choice([-2,-1,1,2,m])))
            orders=er+[q[2] for q in quads]
            if not orders: continue
            Zsize=len(roots)+2*len(quads)
            ok=any(o%m for o in orders)
            s=0
            for t in range(p):
                if t in roots: continue
                L=0
                for r,ee in zip(roots,er): L+=ee*lg[(t-r)%p]
                for a,b,f in quads: L+=f*lg[((t-a)**2-nonres*b*b)%p]
                s+=cmath.exp(2j*math.pi*(L%m)/m)
            if ok:
                n+=1; assert abs(s)<=(Zsize-1)*math.sqrt(p)+1e-9,(p,m,roots,er,quads,abs(s))
                worst=max(worst,abs(s)/max(1e-9,(Zsize-1)*math.sqrt(p)))
            else: degen+=1
print('Lemma W tests',n,'max ratio |sum|/bound',round(worst,3),'degenerate (excluded) cases',degen)

import sys, itertools, math, random, ctypes
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
def rank_mod(rows,p):
    rows=[r[:] for r in rows]; rk=0; n=len(rows[0]) if rows else 0
    for c in range(n):
        piv=None
        for i in range(rk,len(rows)):
            if rows[i][c]%p: piv=i;break
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]; inv=pow(rows[rk][c],-1,p)
        rows[rk]=[v*inv%p for v in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(a-f*b)%p for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def h(S,a,b,p):
    if a<0 or b<0: return 0
    return rank_mod([[pow(x,t,p)*pow(y,i,p)%p for t in range(a+1) for i in range(b+1)] for (x,y) in S],p)
def run(p,k,fn):
    e=(p-1)//k; C=sorted({pow(t,k,p) for t in range(1,p)}); D=set(C)|{0}
    sols=[list(map(int,l.split())) for l in open(fn)]
    stats=dict(n=0,maxline=0,maxhyp=0)
    for f in sols:
        if all(f[x]==f[1]*x%p for x in range(p)): continue
        stats['n']+=1
        G=[(x,f[x]) for x in range(p)]
        # property P
        for c in D: assert len({(f[x]-c*x)%p for x in range(p)})==p
        # Lemma square
        for t in range(e+1):
            for i in range(e+1):
                assert sum(pow(x,t,p)*pow(y,i,p) for x,y in G)%p==0,(t,i)
        # is the square sharp? record first nonvanishing outside
        # Lemma dual
        H={}
        for a in range(e+1):
            for b in range(e+1): H[a,b]=h(G,a,b,p)
        for a in range(e+1):
            for b in range(e+1): assert H[a,b]+H[e-a,e-b]<=p
        # lemma inc b,c,d
        for b in range(e+1):
            cs=[h(G,i,b,p)-h(G,i-1,b,p) for i in range(0,e+3)]
            assert cs[0]==min(p,b+1)
            assert all(cs[i+1]<=cs[i] for i in range(len(cs)-1))
            for i in range(len(cs)):
                if cs[i]==0: assert h(G,i-1,b,p)==p
        # lines
        for lam in range(1,p):
            for nu in range(p):
                n=sum(1 for x,y in G if (y-lam*x-nu)%p==0)
                if n<p: stats['maxline']=max(stats['maxline'],n)
                # identity L1
                if lam not in D and 0<n<p:
                    J=[P for P in G if (P[1]-lam*P[0]-nu)%p]
                    def V(P):
                        s=set()
                        for c in D:
                            # y-P1 = c(x-P0), y=lam x+nu
                            x=(P[1]-c*P[0]-nu)*pow(lam-c,-1,p)%p; s.add(x)
                        s.add(P[0]); return s
                    Vs=[V(P) for P in J]
                    tot=sum(len(Vs[i]&Vs[j]) for i in range(len(J)) for j in range(len(J)) if i!=j)
                    assert tot==len(J)*(e+2)*(e+1)
                    assert n < 2*k*k*math.sqrt(p)+4*k*k
        for x0 in range(p):
          for y0 in range(p):
            for Dd in range(1,p):
                n=sum(1 for x,y in G if (x-x0)*(y-y0)%p==Dd)
                stats['maxhyp']=max(stats['maxhyp'],n)
    print(p,k,stats)
run(13,6,'sol_13_6.txt'); run(19,6,'sol_19_6.txt')

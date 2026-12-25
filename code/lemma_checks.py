# Numerical checks of statements used in the paper (each part takes seconds).
import random, sys, math
from itertools import combinations
def primroot(p):
    for g in range(2,p):
        x=1
        for i in range(1,p-1):
            x=x*g%p
            if x==1: break
        else: return g
def sub(p,k):
    g=primroot(p); return sorted({pow(g,k*i,p) for i in range((p-1)//k)})
def rank_mod(M,p):
    M=[r[:] for r in M]; rk=0
    if not M: return 0
    for c in range(len(M[0])):
        piv=next((r for r in range(rk,len(M)) if M[r][c]%p),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; iv=pow(M[rk][c],p-2,p); M[rk]=[x*iv%p for x in M[rk]]
        for r in range(len(M)):
            if r!=rk and M[r][c]%p:
                f=M[r][c]; M[r]=[(x-f*y)%p for x,y in zip(M[r],M[rk])]
        rk+=1
        if rk==len(M): break
    return rk
def h(pts,a,b,p):
    if a<0 or b<0 or not pts: return 0
    return rank_mod([[pow(x,t,p)*pow(y,s,p)%p for t in range(a+1) for s in range(b+1)] for x,y in pts],p)

def partA(p,k):
    # max over non-monomial Moebius sigma of #{c in C: sigma(c) in C}; claim < e/k + 2 sqrt(p)
    C=sub(p,k); Cs=set(C); e=len(C); inv=[0]+[pow(a,p-2,p) for a in range(1,p)]
    best=0
    # sigma(z)=(a z+b)/(c z+d) up to scalar: (a,b,c,d) with c=1 or (c=0,d=1)
    for a in range(p):
        for b in range(p):
            for (c,ds) in ((1,range(p)),(0,(1,))):
                for d in ds:
                    if (a*d-b*c)%p==0: continue
                    if (b==0 and c==0) or (a==0 and d==0): continue
                    n=0
                    for z in C:
                        den=(c*z+d)%p
                        if den and (a*z+b)*inv[den]%p in Cs: n+=1
                    best=max(best,n)
    print("A: p",p,"k",k,"max N_sigma =",best,"bound e/k+2sqrt(p) =",round(e/k+2*math.sqrt(p),2),"e/k=",round(e/k,2))

def partB(p,k,f):
    # Lemma L double count on an actual non-affine solution f
    C=sub(p,k); Cst=[0]+C; e=len(C)
    G=[(x,f[x]) for x in range(p)]; Gs=set(G)
    for x in range(p):
        for c in Cst: pass
    # verify hypothesis
    for (x,y),(u,v) in combinations(G,2):
        s=(v-y)*pow(u-x,p-2,p)%p
        assert s not in Cst, "not a solution"
    done=0
    for lam in range(1,p):
        if lam in C: continue
        for mu in range(p):
            Lpts=[(x,(lam*x+mu)%p) for x in range(p)]
            n1=sum(1 for P in Lpts if P in Gs)
            if n1<2: continue
            J=[P for P in G if (P[1]-lam*P[0]-mu)%p]
            j=len(J)
            V={}
            for (x,y) in J:
                s={x}  # vertical direction
                for c in Cst:
                    # intersection of y'=y+c(x'-x) with y'=lam x'+mu
                    xx=(y-c*x-mu)*pow(lam-c,p-2,p)%p; s.add(xx)
                assert len(s)==e+2 and all((xx,f[xx]) in J for xx in s)
                V[(x,y)]=s
            tot=sum(len(V[P]&V[Q]) for P in J for Q in J if P!=Q)
            assert tot==j*(e+2)*(e+1)
            done+=1
    print("B: p",p,"k",k,"lines with >=2 points checked:",done,"identity sum|V_P n V_P'| = j(e+2)(e+1) OK")

def partC(p,trials=6):
    # structure lemma: sigma(b)=h(a,b)-h(a-1,b); if sigma(b+1)=sigma(b)=s then
    # h(a,b)=|E|+alpha(b+1)+s(a+1)-alpha*s with Psi=gcd of I_{a,b}.  Planted: curve x*B(y)+A(y)=0 (alpha=1, deg v) plus random E.
    random.seed(5)
    for tr in range(trials):
        v=random.choice([1,2,3]); nE=random.choice([0,3,9])
        A=[random.randrange(p) for _ in range(v+1)]; B=[random.randrange(p) for _ in range(v+1)]
        pv=lambda c,y: sum(ci*pow(y,i,p) for i,ci in enumerate(c))%p
        pts={};
        for y in range(p):
            if pv(B,y):
                x=(-pv(A,y))*pow(pv(B,y),p-2,p)%p
                if x not in pts: pts[x]=y
        on=list(pts.items())[:40]
        usedx={x for x,_ in on}; usedy={y for _,y in on}; E=[]
        while len(E)<nE:
            x,y=random.randrange(p),random.randrange(p)
            if x in usedx or y in usedy: continue
            if (pv(A,y)+x*pv(B,y))%p==0: continue
            usedx.add(x);usedy.add(y);E.append((x,y))
        G=on+E; a=8
        sig=[h(G,a,b,p)-h(G,a-1,b,p) for b in range(0,14)]
        out=[]
        for b in range(0,13):
            if sig[b+1]==sig[b] and h(G,a,b,p)<(a+1)*(b+1):
                s=sig[b]; hv=h(G,a,b,p)
                out.append((b,s,hv, nE+1*(b+1)+v*(a+1)-1*v))
        print("C: v",v,"|E|",nE,"n",len(G),"sigma",sig,"(b,s,h,pred if s=v):",out[:4])

if __name__=="__main__":
    # identity (2) in the proof of Lemma "lines", on non-affine examples with k=6
    partB(13,6,[0,2,4,6,11,9,12,5,3,1,7,10,8])
    partB(19,6,[0,2,5,17,10,3,16,15,1,13,12,18,11,9,8,7,6,14,4])
    # formula of the structure lemma on random examples (p=101)
    partC(101)
    # largest N_sigma in the proof of Lemma "lines" versus the bound e/k + 2 sqrt(p)
    partA(61,5)

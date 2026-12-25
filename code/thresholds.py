# Numerical evaluation of the inequalities in the proof of Theorem 1 (Remark "smaller thresholds").
# For each k, finds the least P such that for every real p >= P with e = (p-1)/k >= 4k(k-1) and every
# shape of Psi (bidegree (alpha,s), alpha+s <= k, split into absolutely irreducible components of
# bidegrees (a_i,b_i)), the lower bound of Proposition S minus (k + k^2/8) exceeds the sum of the upper
# bounds of Lemmas L, H, X over the components.  Floating point; the values are indicative only.
import math
def BL(k,p): return 2*k*k*math.sqrt(p)+4*k*k
def BH(k,p): return (4*k*k+4*k)*math.sqrt(p)
def BX(k,p,a,b):
    NX=p+1+2*(a-1)*(b-1)*math.sqrt(p)
    return (k-1)**2*(2*a*b*math.sqrt(p)+a+b)+(k-1)*math.sqrt(2*NX)+2*a*b+2
def ub(k,p,a,b): return max(BL(k,p),BH(k,p)) if (a,b)==(1,1) else BX(k,p,a,b)
def parts(al,s,minc=(1,1)):
    res=[[]]
    for a in range(minc[0],al+1):
        for b in range(1,s+1):
            if (a,b)<minc: continue
            for rest in parts(al-a,s-b,(a,b)): res.append([(a,b)]+rest)
    return res
def bad(k,p):
    e=(p-1)/k
    if e<4*k*(k-1): return True
    for al in range(1,k):
        for s in range(1,k-al+1):
            need=(p+1)/2+al*(e/2-2*k+2)+s*e/2-k-k*k/8
            for comps in parts(al,s):
                if comps and sum(ub(k,p,a,b) for a,b in comps)>=need: return True
    return False
for k in range(3,9):
    lo,hi=10,10**14
    while hi-lo>1:
        mid=(lo+hi)//2
        if bad(k,mid): lo=mid
        else: hi=mid
    # monotonicity spot check above the threshold
    assert not any(bad(k,hi*(1+i/7.0)) for i in range(1,200))
    print("k =",k," threshold ~",hi,"  k^10 =",k**10,"  ok at k^10:",not bad(k,k**10))

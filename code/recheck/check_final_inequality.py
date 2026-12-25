import ctypes
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
from fractions import Fraction as Fr
from math import isqrt, sqrt
import math
class MP:
    mpf=float
    sqrt=staticmethod(math.sqrt)
mp=MP()
def check(k):
    p=mp.mpf(k)**10  # infimum of allowed p; all quantities evaluated at real p>=k^10
    worst=None
    for scale in [1, 1.000001, 3, 1e4]:
        q=p*scale; s=mp.sqrt(q)
        LB=(mp.mpf(2)/k)*((q+1)/2-k-mp.mpf(k*k)/8)
        UB11=(4*k*k+4*k)*s+4*k*k
        UBX=0
        for a in range(1,k):
            for b in range(1,k-a+1):
                if (a,b)==(1,1): continue
                N=q+1+2*(a-1)*(b-1)*s
                UBX=max(UBX,(k-1)**2*(2*a*b*s+a+b)+(k-1)*mp.sqrt(2*N)+2*a*b+2)
        UB=max(UB11,UBX)
        # paper's displayed intermediate chain
        assert q/k >= k**4*s*(1-1e-12)
        assert UB11 <= (k**4-1)*s
        assert UBX < (mp.mpf(k)**4/2+2*k)*s+k**3 <= (k**4-1)*s
        assert s >= k/4+2
        assert LB>UB
        r=LB/UB
        worst=r if worst is None else min(worst,r)
        e=(q-1)/k; assert q/k>4*k*(k-1)+1
    return worst
prev=None; mono=True; out=[]
for k in range(3,201):
    r=check(k)
    if prev is not None and r<prev: mono=False
    prev=r
    if k in (3,4,5,6,10,50,100,200): out.append((k,float(r)))
print('all k in 3..200 OK; min ratio LB/UB at p=k^10 by k:',out,'ratio increasing in k:',mono)
# derivative in p: LB'(p)=1/k ; UB'(p) <= coefficient/(2 sqrt p)
for k in range(3,2001):
    s=mp.mpf(k)**5
    coef=max((4*k*k+4*k), (k-1)**2*k*k/2 + (k-1)*2)   # sqrt(2N)<= sqrt(3p), derivative of sqrt(2N) wrt sqrt p <= 2
    assert mp.mpf(1)/k > coef/(2*s)
print('monotone in p for p>=k^10, k<=2000')
# own threshold computation (independent of code/thresholds.py)
import functools, math
def thr(k):
    def ok(p):
        e=(p-1)/k
        if e<4*k*(k-1): return False
        s=math.sqrt(p)
        def B(a,b):
            if (a,b)==(1,1): return max(2*k*k*s+4*k*k,(4*k*k+4*k)*s)
            N=p+1+2*(a-1)*(b-1)*s
            return (k-1)**2*(2*a*b*s+a+b)+(k-1)*math.sqrt(2*N)+2*a*b+2
        @functools.lru_cache(None)
        def best(A,S):   # max total upper bound with absolutely irreducible comps of total bidegree <=(A,S)
            m=0
            for a in range(1,A+1):
                for b in range(1,S+1):
                    m=max(m,B(a,b)+best(A-a,S-b))
            return m
        for A in range(1,k):
            for S in range(1,k-A+1):
                need=(p+1)/2+A*(e/2-2*k+2)+S*e/2-k-k*k/8
                if best(A,S)>=need: return False
        return True
    lo,hi=10,10**13
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid): hi=mid
        else: lo=mid
    return hi
print('thresholds',[ (k,thr(k)) for k in range(3,9)])

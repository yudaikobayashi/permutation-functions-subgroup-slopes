# Numerical evaluation of the inequalities in the proof of Theorem 1 (Remark "smaller thresholds").
# For each k, finds the least P such that for every real p >= P with e = (p-1)/k >= 4k(k-1) and every
# shape of Psi (bidegree (alpha,s), alpha+s <= k, split into absolutely irreducible components of
# bidegrees (a_i,b_i)), the lower bound of Proposition S minus (k + k^2/8) exceeds the sum of the upper
# bounds of Lemmas L, H, X over the components.  Floating point; the values are indicative only.
import math
def BL(k,p): return 2*k*k*math.sqrt(p)+4*k*k
def BH(k,p): return (4*k*k+4*k)*math.sqrt(p)
def BX_count(k,p,a,b):
    # Lemma X as printed: from point counts on two Kummer covers (Hasse-Weil for function fields)
    s=math.sqrt(p)
    E0=2*(a-1)*(b-1)*s
    E1=(2*k*a*b-2*(a+b)+2)*s+2*k*(a+b)
    E2=(2*k*k*a*b+(2*k*k-4*k)*(a+b)+2)*s+3*k*k*(a+b)
    return E2+2*E1+E0+math.sqrt(2*k*(p+1+E1))+2*a*b
def BX_char(k,p,a,b):
    # the sharper bound of the Remark after Lemma X (from Perel'muter's estimate on the curve)
    NX=p+1+2*(a-1)*(b-1)*math.sqrt(p)
    return (k-1)**2*(2*a*b*math.sqrt(p)+a+b)+(k-1)*math.sqrt(2*NX)+2*a*b+2
BX=BX_count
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
for name,fn in (('Lemma X as printed',BX_count),('bound of the Remark after Lemma X',BX_char)):
  BX=fn
  print(name)
  for k in range(3,9):
      lo,hi=10,10**14
      while hi-lo>1:
          mid=(lo+hi)//2
          if bad(k,mid): lo=mid
          else: hi=mid
      # monotonicity spot check above the threshold
      assert not any(bad(k,hi*(1+i/7.0)) for i in range(1,200))
      print("k =",k," threshold ~",hi,"  k^10 =",k**10,"  ok at k^10:",not bad(k,k**10))

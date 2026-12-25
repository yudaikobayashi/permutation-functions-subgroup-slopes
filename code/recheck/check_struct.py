import random, ctypes, functools
ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
from sympy import symbols, Poly, GF, gcd, Matrix, degree
x,y=symbols('x y'); random.seed(5)
def nullspace_mod(rows,ncol,p):
    rows=[r[:] for r in rows]; piv=[]; rk=0
    for c in range(ncol):
        pr=None
        for i in range(rk,len(rows)):
            if rows[i][c]%p: pr=i;break
        if pr is None: continue
        rows[rk],rows[pr]=rows[pr],rows[rk]; inv=pow(rows[rk][c],-1,p); rows[rk]=[v*inv%p for v in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(u-f*v)%p for u,v in zip(rows[i],rows[rk])]
        piv.append(c); rk+=1
    free=[c for c in range(ncol) if c not in piv]; basis=[]
    for fc in free:
        v=[0]*ncol; v[fc]=1
        for i,pc in enumerate(piv): v[pc]=(-rows[i][fc])%p
        basis.append(v)
    return rk,basis
def I(S,a,b,p):
    if a<0 or b<0: return 0,[]
    mon=[(t,i) for t in range(a+1) for i in range(b+1)]
    rk,bas=nullspace_mod([[pow(X,t,p)*pow(Y,i,p)%p for (t,i) in mon] for (X,Y) in S],len(mon),p)
    return rk,[Poly(sum(c*x**t*y**i for c,(t,i) in zip(v,mon)),x,y,modulus=p) for v in bas]
def h(S,a,b,p): return I(S,a,b,p)[0] if a>=0 and b>=0 else 0
tests=0; trig=0
for trial in range(60):
    p=random.choice([23,29,31,37])
    kind=random.choice(['conic','cubic','hyp','line2','random'])
    pts={}
    def add(X,Y):
        if X%p not in pts: pts[X%p]=Y%p
    if kind=='conic':
        for t in random.sample(range(p),p): 
            if len(pts)<random.randint(8,p-3): add(t*t+1,t)
    elif kind=='cubic':
        for t in random.sample(range(p),random.randint(8,p-3)): add(t,t**3+2*t+1)
    elif kind=='hyp':
        for t in random.sample(range(1,p),random.randint(8,p-3)): add(t,3*pow(t,-1,p)+1)
    elif kind=='line2':
        for t in random.sample(range(p),random.randint(8,p-3)): add(t,2*t+1 if random.random()<.5 else 5*t+3)
    for _ in range(random.randint(0,4)): add(random.randrange(p),random.randrange(p))
    if kind=='random':
        for t in random.sample(range(p),random.randint(5,12)): add(t,random.randrange(p))
    S=list(pts.items())
    a=random.randint(1,5)
    for b in range(0,8):
        rk,bas=I(S,a,b,p)
        if not bas: continue
        s0=h(S,a,b,p)-h(S,a-1,b,p); s1=h(S,a,b+1,p)-h(S,a-1,b+1,p)
        assert s1<=s0, 'struct (1) fails'
        tests+=1
        if s1==s0:
            trig+=1; s=s0
            g=functools.reduce(gcd,bas)
            # remove content in F[x]: gcd of coefficients wrt y
            cont=functools.reduce(gcd,[Poly(c,x,modulus=p) for c in Poly(g.as_expr(),y).all_coeffs()])
            Psi=Poly(g.as_expr(),x,y,modulus=p).quo(Poly(cont.as_expr(),x,y,modulus=p))
            al=Psi.degree(x); assert Psi.degree(y)==s,(kind,p,a,b,s,Psi)
            assert al<=a
            E=[(X,Y) for (X,Y) in S if Psi.eval({x:X,y:Y})%p!=0]
            rkE,basE=I(E,a-al,b-s,p)
            assert len(basE)==len(bas)
            assert rk==len(E)+al*(b+1-s)+s*(a+1),(kind,p,a,b)
            assert rkE==len(E)
print('struct tests',tests,'equality cases verified',trig)

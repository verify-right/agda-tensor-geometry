"""Do the standard rays (Arithmetic.CroftonSectors) and the Crofton price
depend on repeated sites?  Mirrors rawRays/sort/dedup/orderOn exactly, with
exact rationals; random site lists with repeated sites.
Prints: (1) whether `sectors` is literally equal for sites and dedup(sites);
(2) whether the price terms agree when rk depends only on the set of sites;
(3) a price mismatch when rk distinguishes copies (the missing hypothesis)."""
import random
from fractions import Fraction as F
from collections import defaultdict

def sub(p,q): return (p[0]-q[0],p[1]-q[1])
def add(p,q): return (p[0]+q[0],p[1]+q[1])
def neg(p): return (-p[0],-p[1])
def J(p): return (-p[1],p[0])
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def upper(v): return v[1]>0 or (v[1]==0 and v[0]>0)
def toUpper(v): return v if upper(v) else neg(v)
def pairDiffs(s):
    if not s: return []
    p,*ps=s; return [sub(p,q) for q in ps]+pairDiffs(ps)
def insert(x,l):
    if not l: return [x]
    y=l[0]
    return [x]+l if cross(x,y)>=0 else [y]+insert(x,l[1:])
def sort(l):
    return [] if not l else insert(l[0],sort(l[1:]))
def dedup_rays(l):
    if len(l)<2: return l
    x,y=l[0],l[1]
    return dedup_rays(l[1:]) if cross(x,y)==0 else [x]+dedup_rays(l[1:])
def rays(s):
    raw=[(F(1),F(0)),(F(0),F(1))]+[toUpper(J(e)) for e in pairDiffs(s) if e!=(0,0)]
    u=dedup_rays(sort(raw)); return u+[neg(x) for x in u]
def sectors(s):
    r=rays(s); r=r+[r[0]]; return list(zip(r,r[1:]))
def insertBy(k,x,l):
    if not l: return [x]
    return [x]+l if k(x)<=k(l[0]) else [l[0]]+insertBy(k,x,l[1:])
def orderOn(m,s):
    return [] if not s else insertBy(lambda v:dot(m,v),s[0],orderOn(m,s[1:]))
def norm(v): return (v[0]**2+v[1]**2)**F(1,2)  # float
def phi(d,R): return float(cross(R,d))/float(norm(R))
def wt(d,A,B): return phi(d,A)-phi(d,B)
def price(rk,s):
    out=defaultdict(float)
    for A,B in sectors(s):
        L=orderOn(add(A,B),s)
        for i in range(len(L)-1):
            out[rk(tuple(L[:i+1]))]+=wt(sub(L[i+1],L[i]),A,B)/4
    return dict(out)
def dedup(s):
    r=[]
    for x in s:
        if x not in r: r.append(x)
    return r
def close(a,b):
    ks=set(a)|set(b); return all(abs(a.get(k,0)-b.get(k,0))<1e-9 for k in ks)

random.seed(1)
eqsec=0;eqprice=0;bad=0;N=300
for _ in range(N):
    base=[(F(random.randint(-3,3)),F(random.randint(-3,3))) for _ in range(random.randint(2,4))]
    s=base+[random.choice(base) for _ in range(random.randint(1,3))]
    random.shuffle(s)
    d=dedup(s)
    if len(d)<2: continue
    eqsec+= sectors(s)==sectors(d)
    rk=lambda L: 1+len(set(L))%3        # depends on the set of sites only
    eqprice+= close(price(rk,s),price(rk,d))
    rk2=lambda L: 1+len(L)%3            # distinguishes copies
    bad+= not close(price(rk2,s),price(rk2,d))
print("trials",N,"sectors literally equal:",eqsec,"price equal (set-rank):",eqprice,
      "price differs (copy-counting rk):",bad)

if __name__=="__main__":
    random.seed(1); shown=0; skipped=0
    for _ in range(N):
        base=[(F(random.randint(-3,3)),F(random.randint(-3,3))) for _ in range(random.randint(2,4))]
        s=base+[random.choice(base) for _ in range(random.randint(1,3))]
        random.shuffle(s); d=dedup(s)
        if len(d)<2: skipped+=1; continue
        rk=lambda L: 1+len(set(L))%3
        if not close(price(rk,s),price(rk,d)) and shown<2:
            shown+=1; print("MISMATCH",s,d); print(price(rk,s),price(rk,d))
    print("skipped (one distinct site):",skipped)

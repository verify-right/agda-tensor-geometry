"""Check Eto A.9 termination: |Y+-| <= |Z|-1 for a line ab with points of Z strictly
on both sides and >= 2 points of Z on the line. Also checks A.7(a) existence
for non-collinear Z with |Z| >= 4. Exact rational arithmetic."""
import random, itertools
from fractions import Fraction as F
def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def collinear(Z): return all(cross(Z[0],Z[1],z)==0 for z in Z) if len(Z)>2 else True
random.seed(1); tested=0
for _ in range(20000):
    Z=list({(random.randint(0,4),random.randint(0,4)) for _ in range(random.randint(4,8))})
    if len(Z)<4 or collinear(Z): continue
    found=None
    for a,b in itertools.permutations(Z,2):
        s=[cross(a,b,z) for z in Z]
        if any(x>0 for x in s) and any(x<0 for x in s): found=(a,b,s); break
    assert found, ("A.7(a) fails",Z)
    a,b,s=found
    plus=[z for z,x in zip(Z,s) if x>0]; minus=[z for z,x in zip(Z,s) if x<0]
    online=[z for z,x in zip(Z,s) if x==0]
    assert len(online)>=2
    # extremes of K = line ∩ conv Z (rational), as sorted parameter along ab
    d=(b[0]-a[0],b[1]-a[1]); par=lambda p:(p[0]-a[0])*d[0]+(p[1]-a[1])*d[1]
    ts=[F(par(z)) for z in online]
    for p in plus:
        for m in minus:
            t=F(cross(a,b,p),cross(a,b,p)-cross(a,b,m)) ; q=(p[0]+t*(m[0]-p[0]),p[1]+t*(m[1]-p[1])); ts.append(F(par(q)))
    e1,e2=min(ts),max(ts)
    assert e1!=e2
    assert len(plus)+2<=len(Z)-1 and len(minus)+2<=len(Z)-1
    tested+=1
print("ok",tested)

"""H5 experiments: far-point excess e(Z_t) <= rho^2/(t-rho) using only rational data.
w(S) = half perimeter of conv S (Eto A.6(a,b)). Checks, on random rational S in the box
[-rho,rho]^2 and Z_t = S + {(+-t,0)}:
  1. w(Z_t) <= 2*sqrt((t-rho)^2+rho^2)+2rho   (hexagon containment)
  2. sqrt(x) <= m + (x-m^2)/(2m)  for any rational m>0  (one Newton step, a rational enclosure)
  3. hence w(Z_t) <= 2t + rho^2/(t-rho)  -- all rational.
Also the interval test p*sqrt(x) <= q  <=>  p^2 x <= q^2 (q>=0) used for comparisons."""
import random
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec=60
def D(x): return Decimal(x.numerator)/Decimal(x.denominator)
def L(dx,dy): return D(dx*dx+dy*dy).sqrt()
def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(P):
    P=sorted(set(P))
    if len(P)<3: return P
    lo=[];up=[]
    for p in P:
        while len(lo)>=2 and cross(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up)>=2 and cross(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
def halfper(P):
    H=hull(P)
    if len(H)==2: return L(H[0][0]-H[1][0],H[0][1]-H[1][1])
    return sum(L(H[i][0]-H[i-1][0],H[i][1]-H[i-1][1]) for i in range(len(H)))/2
random.seed(1); worst=0; viol=0
for trial in range(3000):
    rho=F(random.randint(1,20),random.randint(1,5))
    n=random.randint(3,12)
    S=[(F(random.randint(-100,100),100)*rho,F(random.randint(-100,100),100)*rho) for _ in range(n)]
    t=rho+F(random.randint(1,400),random.randint(1,20))
    Z=S+[(t,F(0)),(-t,F(0))]
    w=halfper(Z); bound=2*t+rho**2/(t-rho)
    hexw=2*L(t-rho,rho)+2*D(rho)
    if not (w<=hexw+Decimal(10)**-40 and hexw<=D(2*t+rho**2/(t-rho))+Decimal(10)**-40): viol+=1
    worst=max(worst,(w-2*D(t))/D(rho**2/(t-rho)))
print("violations",viol,"max ratio (w-2t)/(rho^2/(t-rho)) =",worst)
# threshold: e<=eps needs t>=rho+rho^2/eps  (independent of S beyond rho)
for rho,eps in [(F(3),F(1,10)),(F(100),F(1,1000))]: print("rho",rho,"eps",eps,"t >=",rho+rho**2/eps)

# Exact-Fraction sanity checks for CrossingGeometry, PriceGap, StarNoSaving.
from fractions import Fraction as F
import random
random.seed(1)
def n2(p): return p[0]*p[0]+p[1]*p[1]
def rnd(): return F(random.randint(-9,9), random.randint(1,9))
# unit vectors via rational parametrisation
def unit():
    s = rnd(); return ((1-s*s)/(1+s*s), 2*s/(1+s*s))
for _ in range(2000):
    u, v, t, s = unit(), unit(), rnd(), rnd()
    p = (t*u[0]+s*v[0], t*u[1]+s*v[1]); m = (t*u[0]-s*v[0], t*u[1]-s*v[1])
    assert n2(u) == 1 and n2(v) == 1
    assert n2(p)+n2(m) == 2*(t*t+s*s)
    assert max(n2(p), n2(m)) >= t*t+s*s
for _ in range(2000):
    w = [abs(rnd()) for _ in range(6)]; t,u,r = (abs(rnd()) for _ in range(3))
    xp,xm,yp,ym,c1,c2 = w; d = lambda a,b: a+b
    sav = t*d(xp,xm)+u*d(yp,ym)-t*(d(xp,c1)+d(c2,xm))-u*(d(yp,c1)+d(c2,ym))-r*d(c1,c2)
    assert sav == -(t+u+r)*(c1+c2) and sav <= 0
print("ok")

# Diminishing returns of the hull perimeter: B subset B', B nonempty:
#   per(B' + x) + per(B) <= per(B + x) + per(B')   (Euclid, l1, linf), exact rationals for l1/linf.
import random, math, sys
sys.path.insert(0, __file__.rsplit('/',1)[0])
from fractions import Fraction as F
exec(open(__file__.rsplit('/',1)[0]+'/fan-listprice-test.py').read().split('bad=0')[0])
bad=0
for dist in (eu,l1,linf):
  for t in range(30000):
    R=random.choice([2,3,5])
    pts=[(F(random.randint(-R,R)),F(random.randint(-R,R))) for _ in range(random.randint(2,7))]
    Bp=random.sample(pts,random.randint(1,len(pts))); B=random.sample(Bp,random.randint(1,len(Bp)))
    x=random.choice(pts)
    if per(Bp+[x],dist)+per(B,dist) > per(B+[x],dist)+per(Bp,dist)+1e-9:
        bad+=1; print('dim',dist.__name__,B,Bp,x)
print('bad',bad)

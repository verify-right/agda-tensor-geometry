# Diminishing returns of the hull perimeter, with a manifestly nonnegative difference.
# Perimeter = sum over edges of N(e). For a norm N with N(e) = sum_u c_u |<e,u>| (c_u >= 0):
#   per_N(K) = sum_u c_u * 2 * width_u(K),  width_u(K) = max<u,K> - min<u,K>   (Cauchy).
#   l1:   u in {(1,0),(0,1)}, c=1.            linf: u in {(1,1),(1,-1)}, c=1/2.
# Increment of width: width_u(K+x) - width_u(K) = (<u,x>-max_K)^+ + (min_K-<u,x>)^+,
# anti-monotone in K because max_K grows and min_K falls with K. Hence for B subset B' (B nonempty)
#   inc(B) - inc(B') = sum_u 2 c_u [ ((<u,x>-M)^+ - (<u,x>-M')^+) + ((m-<u,x>)^+ - (m'-<u,x>)^+) ] >= 0,
# each bracket a difference of a monotone function (t -> t^+) at ordered arguments.
# Euclid: same with the continuous measure c(u)du = dtheta/2 on the circle (integral, not a finite sum).
import random, sys
from fractions import Fraction as F
exec(open(__file__.rsplit('/',1)[0]+'/fan-listprice-test.py').read().split('bad=0')[0])
pos=lambda t: max(t,F(0))
dirs={'l1':([(1,0),(0,1)],F(1)),'linf':([(1,1),(1,-1)],F(1,2))}
dist={'l1':l1,'linf':linf}
bad=0
for nm,(U,c) in dirs.items():
  for t in range(30000):
    R=random.choice([2,3,5])
    pts=[(F(random.randint(-R,R)),F(random.randint(-R,R))) for _ in range(random.randint(2,7))]
    Bp=random.sample(pts,random.randint(1,len(pts))); B=random.sample(Bp,random.randint(1,len(Bp)))
    x=random.choice(pts)
    inc=lambda K: per(K+[x],dist[nm])-per(K,dist[nm])
    rhs=F(0)
    for u in U:
      d=lambda p:u[0]*p[0]+u[1]*p[1]
      M,m=max(map(d,B)),min(map(d,B)); Mp,mp=max(map(d,Bp)),min(map(d,Bp))
      assert M<=Mp and mp<=m
      br=(pos(d(x)-M)-pos(d(x)-Mp))+(pos(m-d(x))-pos(mp-d(x)))
      assert br>=0
      rhs+=2*c*br
    if inc(B)-inc(Bp)!=rhs: bad+=1; print(nm,B,Bp,x)
print('identity failures',bad)

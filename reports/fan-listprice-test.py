import random, itertools
from fractions import Fraction as F
def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(P):
    P=sorted(set(P))
    if len(P)<=1: return P
    lo=[]
    for p in P:
        while len(lo)>=2 and cross(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    up=[]
    for p in reversed(P):
        while len(up)>=2 and cross(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
import math
def per(P,dist):
    H=hull(P)
    if len(H)<=1: return 0
    return sum(dist(H[i],H[(i+1)%len(H)]) for i in range(len(H)))
def eu(a,b): return math.hypot(a[0]-b[0],a[1]-b[1])
def l1(a,b): return abs(a[0]-b[0])+abs(a[1]-b[1])
def linf(a,b): return max(abs(a[0]-b[0]),abs(a[1]-b[1]))
bad=0
for dist in (eu,l1,linf):
  for t in range(20000):
    R=random.choice([2,3,5])
    pts=[(F(random.randint(-R,R)),F(random.randint(-R,R))) for _ in range(random.randint(1,6))]
    A=random.sample(pts,random.randint(1,len(pts))); B=random.sample(pts,random.randint(1,len(pts)))
    I=[p for p in A if p in B]
    if I:
        if per(A+B,dist)+per(I,dist) > per(A,dist)+per(B,dist)+1e-9: bad+=1; print('sub',dist.__name__,A,B)
    x=random.choice(pts)
    if per(A,dist)>per(A+[x],dist)+1e-9: bad+=1; print('grows',A,x)
print('bad',bad)

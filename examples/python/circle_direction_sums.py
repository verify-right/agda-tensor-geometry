import math, random
from fractions import Fraction as F
def hull(P):
    P=sorted(set(P))
    def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[];up=[]
    for p in P:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
def per(H): return sum(math.dist(H[i],H[(i+1)%len(H)]) for i in range(len(H)))
def wdir(P,n):  # equal weights, n directions on half circle, c=pi/n -> width mean
    s=0
    for k in range(n):
        t=math.pi*k/n; u=(math.cos(t),math.sin(t))
        v=[u[0]*x+u[1]*y for x,y in P]; s+=max(v)-min(v)
    return s/n*math.pi   # Cauchy: per = int_0^pi width
random.seed(1)
P=[(random.randint(-9,9),random.randint(-9,9)) for _ in range(12)]; H=hull(P)
print("per",per(H))
for n in (2,4,8,16,64,256): print(n,wdir(H,n))
# rational-angle directions: Pythagorean (3,4),(5,12),... uniform weights?
sq=[(0,0),(1,0),(1,1),(0,1)]
print("square per",4,"dirs {x,y}:",)
# exact: square, directions (1,0),(0,1) weights c: width=1 each
# Cauchy weights for polygon with edge normals in set S: need c_j = half arc between neighbours
dirs=[(1,0),(0,1),(1,1),(1,-1)]
ang=sorted(math.atan2(y,x)%math.pi for x,y in [(1,0),(1,1),(0,1),(-1,1)])
print(ang)
# weights = half of arc to neighbours (angles on [0,pi)), per formula for polygon with edge normals set
w=[(ang[(i+1)%4]-ang[i-1])%(math.pi*2) /2 if False else None for i in range(4)]
def exact(P,dirs_ang,wts):
    s=0
    for a,c in zip(dirs_ang,wts):
        u=(math.cos(a),math.sin(a)); v=[u[0]*x+u[1]*y for x,y in P]; s+=c*(max(v)-min(v))
    return s
# octagon-like body with normals at k*pi/4: regular octagon of unit-edge normals; weights sin-type
import itertools
O=hull([(math.cos(math.pi/8+k*math.pi/4),math.sin(math.pi/8+k*math.pi/4)) for k in range(8)])
A=[k*math.pi/4 for k in range(4)]
# edge normals of O are at angles k*pi/4. Exact weights for width-sum = per: per = int width. width piecewise sinusoid -> weights are NOT arc lengths in general.
print("octagon per",per(O),"equal-weight pi/4*sum",exact(O,A,[math.pi/4]*4))

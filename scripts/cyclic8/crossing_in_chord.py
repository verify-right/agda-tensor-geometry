# Check: for a convex polygon (ccw), direction u, level c, the crossing of any segment a b
# (<u,a> >= c > <u,b>) with the line lies in [x1,x2] where x1 = crossing of the exit edge
# (first falling edge leaving the half-plane from the max-vertex rotation) and x2 = entry edge crossing.
import random, math
from fractions import Fraction as F
def hull(pts):
    pts=sorted(set(pts))
    def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[]
    for p in pts:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    up=[]
    for p in reversed(pts):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
dot=lambda u,a:u[0]*a[0]+u[1]*a[1]
bad=0;tot=0
for _ in range(3000):
    P=hull([(F(random.randint(-9,9)),F(random.randint(-9,9))) for _ in range(random.randint(3,9))])
    if len(P)<3: continue
    u=(F(random.randint(-3,3)),F(random.randint(-3,3)))
    if u==(0,0): continue
    vals=[dot(u,p) for p in P]
    if max(vals)==min(vals): continue
    c=F(random.randint(int(min(vals))*2,int(max(vals))*2),2)
    n=len(P)
    # rotate to start at a max vertex; walk: D falling then U rising
    k=max(range(n),key=lambda i:vals[i]); W=P[k:]+P[:k]
    # exit edge: first edge (q,q+ed) with <u,q> >= c > <u,q+ed>; entry edge: (r,r+ed') with <u,r> < c <= <u,r+ed'>
    ex=en=None
    for i in range(n):
        a,b=W[i],W[(i+1)%n]
        if dot(u,a)>=c>dot(u,b) and ex is None: ex=(a,b)
        if dot(u,a)<c<=dot(u,b) and en is None: en=(a,b)
    if ex is None or en is None: continue
    def cr_pt(a,b):
        t=(c-dot(u,a))/(dot(u,b)-dot(u,a)); return (a[0]+t*(b[0]-a[0]),a[1]+t*(b[1]-a[1]))
    x1,x2=cr_pt(*ex),cr_pt(*en)
    w=(u[1],-u[0]); h=dot(w,(x2[0]-x1[0],x2[1]-x1[1]))
    for a in P:
        for b in P:
            if dot(u,a)>=c>dot(u,b):
                z=cr_pt(a,b); tau=dot(w,(z[0]-x1[0],z[1]-x1[1]))
                tot+=1
                if not (0<=tau<=h): bad+=1
print(tot,bad)

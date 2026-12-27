"""Canonical Crofton width W* = quarter(sum over sectors of 2*width) equals the hull perimeter
for ANY site list (float quadrature over the circle); the cyclic-edge sum W of CroftonFourSitePrice equals
W* only when the cycle is the convex hull in cyclic order.  Also: wL (half hull perimeter) = W*/2 always."""
import math, random
def hull(pts):
    pts = sorted(set(pts))
    if len(pts) < 3: return pts
    def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[]; 
    for p in pts:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    up=[]
    for p in reversed(pts):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
def per(c): return sum(math.dist(c[i],c[(i+1)%len(c)]) for i in range(len(c))) if len(c)>1 else 0.0
if len(hull([(0,0),(1,0)]))==2: pass
def wstar(pts, N=20000):
    s=0.0
    for k in range(N):
        t=2*math.pi*(k+.5)/N; d=[p[0]*math.cos(t)+p[1]*math.sin(t) for p in pts]
        s+=2*(max(d)-min(d))
    return s/N*2*math.pi/4
random.seed(3); worst=0
for _ in range(200):
    pts=[(random.randint(-6,6),random.randint(-6,6)) for _ in range(random.randint(2,8))]
    h=hull(pts); P=per(h) if len(h)>2 else 2*math.dist(h[0],h[-1]) if len(h)>1 else 0
    worst=max(worst,abs(wstar(pts)-P))
print("max |W* - hull perimeter| over 200 random lists (2..8 sites):",worst)
sq=[(0,0),(1,0),(1,1),(0,1)]; cr=[(0,0),(1,1),(1,0),(0,1)]
print("unit square cyclic sum",per(sq),"W*",wstar(sq)); print("crossed cycle sum",per(cr),"W*",wstar(cr))

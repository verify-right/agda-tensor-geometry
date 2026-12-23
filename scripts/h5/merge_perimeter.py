# Check: merging angle-sorted edge lists of two convex polygons gives
# edges whose l1 length sum is additive and whose vertex set is in A+B.
import random, itertools, math
from fractions import Fraction as F
def hull(pts):
    pts=sorted(set(pts))
    def half(p):
        h=[]
        for q in p:
            while len(h)>=2 and (h[-1][0]-h[-2][0])*(q[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(q[0]-h[-2][0])<=0: h.pop()
            h.append(q)
        return h
    lo=half(pts); up=half(pts[::-1]); return lo[:-1]+up[:-1]
def edges(h): return [(h[(i+1)%len(h)][0]-h[i][0],h[(i+1)%len(h)][1]-h[i][1]) for i in range(len(h))]
l1=lambda e:abs(e[0])+abs(e[1])
for _ in range(300):
    A=hull([(F(random.randint(-9,9)),F(random.randint(-9,9))) for _ in range(6)])
    B=hull([(F(random.randint(-9,9)),F(random.randint(-9,9))) for _ in range(6)])
    if len(A)<3 or len(B)<3: continue
    S=hull([(a[0]+b[0],a[1]+b[1]) for a in A for b in B])
    assert sum(map(l1,edges(S)))==sum(map(l1,edges(A)))+sum(map(l1,edges(B)))
print("ok")

# Consistency test of the list-price laws (ListPrice, pair-wire, flat<=, cut-sub+) for
# delta(Z) = half the perimeter of conv Z (0 on a point, |pq| on two points, width on a line).
import random, math, itertools
def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(P):
    P=sorted(set(P))
    if len(P)<=2: return P
    lo=[]; 
    for p in P:
        while len(lo)>=2 and cross(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    up=[]
    for p in reversed(P):
        while len(up)>=2 and cross(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
def delta(Z):
    H=hull(Z)
    if len(H)<=1: return 0.0
    if len(H)==2: return math.dist(*H)
    return sum(math.dist(H[i],H[(i+1)%len(H)]) for i in range(len(H)))/2
eps=1e-9; bad=0
random.seed(1)
for _ in range(20000):
    pts=[(random.randint(0,4),random.randint(0,4)) for _ in range(random.randint(1,8))]
    A=pts[:random.randint(1,len(pts))]; B=pts[random.randint(0,len(pts)-1):]
    I=[x for x in A if x in B]
    if not I: continue
    if delta(A+B)+delta(I) > delta(A)+delta(B)+eps: bad+=1; print("sub fails",A,B)
    if delta(A) > delta(A+B)+eps: bad+=1; print("grows fails")
print("delta point/pair:",delta([(0,0)]),delta([(0,0),(1,0)]))
# cut-sub+ and flat<= on a line (collinear): price = width
print("violations:",bad)

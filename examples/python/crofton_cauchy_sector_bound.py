"""A.10 width bound: per-direction decomposition behind wL <= half W*.
For hull H (ccw, angle-sorted edges e_i) and sites S, every direction u satisfies
  sum_i |<u,e_i>| = 2*(max_H - min_H) <= 2*(max_S - min_S)   (equality iff hull vertices attain extremes)
and positive edges are cyclically contiguous. Integrating over sectors gives perimeter(H) <= W*.
Checks both facts exactly on random integer lists and sectors (rays +-J(p-q), axes)."""
import random, math
from fractions import Fraction as F
def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(pts):
    pts=sorted(set(pts))
    if len(pts)<3: return pts
    lo=[]
    for p in pts:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    up=[]
    for p in reversed(pts):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
random.seed(1); bad=0; noncontig=0; n=0
for _ in range(3000):
    S=[(random.randint(-5,5),random.randint(-5,5)) for _ in range(random.randint(2,9))]
    H=hull(S)
    if len(H)<2: continue
    E=[(H[(i+1)%len(H)][0]-H[i][0],H[(i+1)%len(H)][1]-H[i][1]) for i in range(len(H))]
    if len(H)==2: E=[E[0],(-E[0][0],-E[0][1])]
    for _ in range(20):
        u=(random.randint(-9,9),random.randint(-9,9))
        if u==(0,0): continue
        n+=1
        d=lambda p:u[0]*p[0]+u[1]*p[1]
        s=sum(abs(d(e)) for e in E)
        wS=2*(max(map(d,S))-min(map(d,S))); wH=2*(max(map(d,H))-min(map(d,H)))
        if not (s==wH and wH<=wS): bad+=1
        sg=[d(e)>0 for e in E]
        ch=sum(1 for i in range(len(sg)) if sg[i]!=sg[i-1])
        if ch>2: noncontig+=1
print("directions",n,"violations",bad,"non-contiguous positive runs",noncontig)

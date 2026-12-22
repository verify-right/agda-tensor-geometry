# Random check of R22 and the cone lemma on rational convex polygons.
# Polygon = edge list E+ ++ E-, each half sorted by angle; closure sum 0.
import random, math
from fractions import Fraction as F
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def up(e): return e[1]>0 or (e[1]==0 and e[0]>0)
def rnd(): return F(random.randint(-5,5), random.randint(1,3))
def poly():
    while True:
        k=random.randint(2,6); es=[]
        for _ in range(k):
            e=(rnd(),rnd())
            if e!=(0,0): es.append(e)
        s=(sum(e[0] for e in es),sum(e[1] for e in es))
        if s!=(0,0): es.append((-s[0],-s[1]))
        es=[e for e in es if e!=(0,0)]
        # split by half, sort by angle
        P=sorted([e for e in es if up(e)],key=lambda e:math.atan2(e[1],e[0]))
        M=sorted([e for e in es if not up(e)],key=lambda e:math.atan2(-e[1],-e[0]))
        if sum(e[0] for e in es)==0 and sum(e[1] for e in es)==0: return P,M
bad=0
for _ in range(20000):
    P,M=poly(); u=(rnd(),rnd()); E=P+M
    pts=[(F(0),F(0))]
    for e in E: pts.append((pts[-1][0]+e[0],pts[-1][1]+e[1]))
    g=[u[0]*p[0]+u[1]*p[1] for p in pts]
    lhs=max(g)-min(g); rhs=sum(abs(u[0]*e[0]+u[1]*e[1]) for e in E)/2
    if lhs!=rhs: bad+=1
    # cone lemma: x<y in P, g(x)>0>g(y) => v_y<0 where g(e)=cross(v,e), v=(u1,-u0)... g=cross(v,e)=v0 e1 - v1 e0 => v=(u1,-u0)
    v=(u[1],-u[0])
    for i in range(len(P)):
        for j in range(i+1,len(P)):
            gi=u[0]*P[i][0]+u[1]*P[i][1]; gj=u[0]*P[j][0]+u[1]*P[j][1]
            if gi>0>gj and not v[1]<0: bad+=1
            if gi<0<gj and not v[1]>0: bad+=1
print("violations",bad)

# R26 support form: max over subset sums of <u,s> equals max-min over vertices.
import itertools
bad=0
for _ in range(2000):
    P,M=poly(); u=(rnd(),rnd()); E=P+M
    if len(E)>8: continue
    g=[u[0]*e[0]+u[1]*e[1] for e in E]
    z=sum(max(x,0) for x in g)
    best=max(sum(g[i] for i in range(len(E)) if m>>i&1) for m in range(1<<len(E)))
    pts=[F(0)]
    for x in g: pts.append(pts[-1]+x)
    if best!=z or max(pts)-min(pts)!=z: bad+=1
print("support violations",bad)

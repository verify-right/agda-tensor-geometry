# Sanity tests for the statements of items 1-3 (random convex rational polygons).
import random
from fractions import Fraction as F
def cross(x,y): return x[0]*y[1]-x[1]*y[0]
def dot(u,x): return u[0]*x[0]+u[1]*x[1]
def upper(e): return e[1]>0 or (e[1]==0 and e[0]>0)
def rnd_poly():
    n=random.randint(2,6)
    es=[(F(random.randint(-5,5)),F(random.randint(-5,5))) for _ in range(n)]
    es=[e for e in es if e!=(0,0)]
    s=(sum(e[0] for e in es),sum(e[1] for e in es))
    if s!=(0,0): es.append((-s[0],-s[1]))
    es=[e for e in es if e!=(0,0)]
    if not es: return None
    import math
    ang=lambda e: math.atan2(float(e[1]),float(e[0]))%(2*math.pi)
    es.sort(key=ang)
    up=[e for e in es if upper(e)]; lo=[e for e in es if not upper(e)]
    return up,lo
def rotation(up,lo,u):
    E=up+lo; n=len(E); p=[dot(u,e) for e in E]
    # choose rotation: D++U with D<=0, U>=0 ; edges = c++d, d++c = D++U
    for k in range(n):
        R=E[k:]+E[:k]
        for m in range(n+1):
            D,U=R[:m],R[m:]
            if all(dot(u,e)<=0 for e in D) and all(dot(u,e)>=0 for e in U):
                return D,U,R
    return None
def sorted_(L): return all(cross(L[i],L[j])>=0 for i in range(len(L)) for j in range(i+1,len(L)))
random.seed(1); bad=[0,0,0]; N=0
for _ in range(20000):
    pl=rnd_poly()
    if not pl: continue
    up,lo=pl; u=(F(random.randint(-3,3)),F(random.randint(-3,3)))
    if u==(0,0): continue
    r=rotation(up,lo,u)
    if not r: continue
    D,U,R=r; N+=1
    if not (sorted_(D) and sorted_(U)): bad[0]+=1
    # item 1: h = along u (sum of cut-off run) >= 0 ; run endpoints at level c
    pts=[(F(0),F(0))]
    for e in R: pts.append((pts[-1][0]+e[0],pts[-1][1]+e[1]))
    c=F(random.randint(-8,8))/2
    # exit/entry: first crossing below c in D, first return in U
    vs=[dot(u,p) for p in pts]
    if vs[0]<c: continue
    i=next((i for i in range(len(R)) if vs[i+1]<c),None)
    if i is None: continue
    j=next(j for j in range(i+1,len(R)+1) if vs[j]>=c)
    t=(vs[i]-c)/(vs[i]-vs[i+1]) ; s=(c-vs[j-1])/(vs[j]-vs[j-1])
    x1=(pts[i][0]+t*R[i][0],pts[i][1]+t*R[i][1]); x2=(pts[j-1][0]+s*R[j-1][0],pts[j-1][1]+s*R[j-1][1])
    ch=(x2[0]-x1[0],x2[1]-x1[1])
    h=u[1]*ch[0]-u[0]*ch[1]
    if h<0: bad[1]+=1
print(N,bad)

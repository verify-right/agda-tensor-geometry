# Test the T-order strengthening on the rotation Agda chooses (ClipRotateSorted):
#  u1>=0: U = B2 ++ A1, D = B1 ++ A2 ; u1<0: U = B1 ++ A2, D = B2 ++ A1.
import random, math
from fractions import Fraction as F
def cross(x,y): return x[0]*y[1]-x[1]*y[0]
def dot(u,x): return u[0]*x[0]+u[1]*x[1]
def upper(e): return e[1]>0 or (e[1]==0 and e[0]>0)
def poly():
    n=random.randint(2,7)
    es=[(F(random.randint(-3,3)),F(random.randint(-3,3))) for _ in range(n)]
    es=[e for e in es if e!=(0,0)]
    s=(sum(e[0] for e in es),sum(e[1] for e in es))
    if s!=(0,0): es.append((-s[0],-s[1]))
    es=[e for e in es if e!=(0,0)]
    if not es: return None
    ang=lambda e: math.atan2(float(e[1]),float(e[0]))%(2*math.pi)
    es.sort(key=ang)
    return [e for e in es if upper(e)],[e for e in es if not upper(e)]
def takewhile(p,L):
    i=0
    while i<len(L) and p(L[i]): i+=1
    return L[:i],L[i:]
def agda_rot(up,lo,u):
    f=lambda e:dot(u,e)
    if u[0]>=0:
        A1,B1=takewhile(lambda e:f(e)>=0,up); A2,B2=takewhile(lambda e:f(e)<=0,lo)
        return B1+A2, B2+A1
    A1,B1=takewhile(lambda e:f(e)<=0,up); A2,B2=takewhile(lambda e:f(e)>=0,lo)
    return B2+A1, B1+A2
random.seed(3); N=0; bad=[0,0,0]
for _ in range(60000):
    p=poly()
    if not p: continue
    up,lo=p; u=(F(random.randint(-2,2)),F(random.randint(-2,2)))
    D,U=agda_rot(up,lo,u); N+=1
    v=(u[1],-u[0])
    assert all(dot(u,e)<=0 for e in D) and all(dot(u,e)>=0 for e in U)
    for i,x in enumerate(U):
        for y in U[i+1:]:
            if dot(u,x)==0==dot(u,y) and dot(v,x)<0<dot(v,y): bad[0]+=1
    for i,x in enumerate(D):
        for y in D[i+1:]:
            if dot(u,x)==0==dot(u,y) and dot(v,x)>0>dot(v,y): bad[1]+=1
    # convexity from each D-edge ed: all vertices left of ed
    R=D+U; pts=[(F(0),F(0))]
    for e in R: pts.append((pts[-1][0]+e[0],pts[-1][1]+e[1]))
    for i,e in enumerate(D):
        if dot(u,e)<0 and any(cross(e,(w[0]-pts[i][0],w[1]-pts[i][1]))<0 for w in pts): bad[2]+=1
print(N,bad)

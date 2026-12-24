# Calibration of directional-width weights: sum_j c_j |<u_j,t_i>| = kappa for every direction t_i.
# Then wDir D K = (kappa/2) * sum_e |lambda_e| for K with edges lambda_e * t_i.
# kappa = 1 gives the half perimeter wL; kappa = 2 gives the perimeter.
import random
from fractions import Fraction as F
from itertools import product
def cab(D,e): return sum(c*abs(u[0]*e[0]+u[1]*e[1]) for u,c in D)
def hull(P):
    P=sorted(set(P))
    cr=lambda o,a,b:(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[];up=[]
    for p in P:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
def wid(u,H):
    v=[u[0]*x[0]+u[1]*x[1] for x in H]; return max(v)-min(v)
def wdir(D,H): return sum(c*wid(u,H) for u,c in D)
T2=[(F(1),F(0)),(F(0),F(1))]
T6=T2+[(F(3,5),F(4,5)),(F(-4,5),F(3,5)),(F(4,5),F(3,5)),(F(-3,5),F(4,5))]
D2=[(t,F(1)) for t in T2]
D6=[(T6[0],F(1,3)),(T6[1],F(1,3))]+[(t,F(5,21)) for t in T6[2:]]
for name,T,D in (("2",T2,D2),("6",T6,D6)):
    print(name,[cab(D,t) for t in T])
    random.seed(3)
    for _ in range(200):
        # random closed convex polygon with edges in T: hull of a Minkowski sum of segments (zonogon)
        pts=[(F(0),F(0))]
        for t in T:
            l=F(random.randint(0,4)); pts=[(p[0]+a*l*t[0],p[1]+a*l*t[1]) for p in pts for a in (0,1)]
        H=hull(pts)
        if len(H)<3: continue
        per=sum(((H[i][0]-H[i-1][0])**2+(H[i][1]-H[i-1][1])**2)**F(1,2) for i in range(len(H)))
        lam=sum(abs(F((H[i][0]-H[i-1][0]),1)*0) for i in range(len(H)))
        assert wdir(D,H)*2==sum(cab(D,(H[i][0]-H[i-1][0],H[i][1]-H[i-1][1])) for i in range(len(H)))
        assert abs(float(wdir(D,H))-float(per)/2)<1e-9,(wdir(D,H),per)
    print(name,"ok: wDir = half Euclidean perimeter on zonogons")

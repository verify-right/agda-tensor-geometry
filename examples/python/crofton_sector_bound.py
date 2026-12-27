"""A.10 sector bound: checks H2 and H3 of Arithmetic.HullSectorBound on random integer site lists.
Sectors: consecutive rays of +-(1,0), +-(0,1), +-J(p-q), merged by direction, counterclockwise.
wt d A B = (A x d)/|A| - (B x d)/|B|  (Arithmetic.CroftonSum.wt), sv e = e if <A+B,e> > 0 else -e.
 H2  Compat A B d and <A+B,d> >= 0  =>  wt d A B >= 0 (and cross A B > 0 on every sector);
     without Compat the implication fails (counterexample count reported).
 H3  sum over hull edges of wt (sv e) A B <= 2 wt(a-b) A B, with
     sum_e sv e = 2(a-b) as vectors, for a = argmax, b = argmin of <A+B,.> over the sites."""
import random, math
from math import gcd, atan2, hypot
def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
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
def prim(v):
    g=gcd(abs(v[0]),abs(v[1])); return (v[0]//g,v[1]//g)
def rays(S):
    R={(1,0),(-1,0),(0,1),(0,-1)}
    for p in S:
        for q in S:
            e=(p[0]-q[0],p[1]-q[1])
            if e!=(0,0):
                j=(-e[1],e[0]); R.add(prim(j)); R.add(prim((-j[0],-j[1])))
    R=sorted(R,key=lambda v:atan2(v[1],v[0]))
    return [(R[i],R[(i+1)%len(R)]) for i in range(len(R))]
def compat(A,B,e): return (dot(A,e)>=0 and dot(B,e)>=0) or (dot(A,e)<=0 and dot(B,e)<=0)
def wt(d,A,B): return cross(A,d)/hypot(*A)-cross(B,d)/hypot(*B)
random.seed(7); n2=n2bad=n2nc=n2ncbad=n3=n3bad=nvec=nvecbad=ncr=ncrbad=0
for _ in range(1500):
    S=[(random.randint(-5,5),random.randint(-5,5)) for _ in range(random.randint(2,8))]
    H=hull(S)
    if len(H)<2: continue
    E=[(H[(i+1)%len(H)][0]-H[i][0],H[(i+1)%len(H)][1]-H[i][1]) for i in range(len(H))]
    if len(H)==2: E=[E[0],(-E[0][0],-E[0][1])]
    for A,B in rays(S):
        ncr+=1
        if cross(A,B)<=0: ncrbad+=1
        m=(A[0]+B[0],A[1]+B[1])
        for _ in range(10):
            d=(random.randint(-9,9),random.randint(-9,9))
            if dot(m,d)>=0:
                if compat(A,B,d):
                    n2+=1
                    if wt(d,A,B)<-1e-9: n2bad+=1
                else:
                    n2nc+=1
                    if wt(d,A,B)<-1e-9: n2ncbad+=1
        sv=[e if dot(m,e)>0 else (-e[0],-e[1]) for e in E]
        V=(sum(v[0] for v in sv),sum(v[1] for v in sv))
        a=max(S,key=lambda p:dot(m,p)); b=min(S,key=lambda p:dot(m,p))
        t=(2*(a[0]-b[0]),2*(a[1]-b[1]))
        nvec+=1
        if V!=t: nvecbad+=1
        n3+=1
        if sum(wt(v,A,B) for v in sv)>wt(t,A,B)+1e-9: n3bad+=1
print("sectors",ncr,"cross<=0:",ncrbad)
print("H2 with Compat:",n2,"violations",n2bad,"| without Compat:",n2nc,"violations",n2ncbad)
print("H3 vector identity:",nvec,"violations",nvecbad,"| inequality:",n3,"violations",n3bad)

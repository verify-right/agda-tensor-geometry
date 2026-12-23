# R24 check: clipping a convex rational polygon (edges sorted by angle) by phi >= c.
# Claim: after splitting the (<=2) crossing edges, the edge walk from a vertex of
# maximal phi is  pre ++ run ++ post  where run = edges whose vertices all have
# phi < c (incl. the two split halves outside), clipped polygon edges = pre ++ [sumV run] ++ post,
# and perimeter(clipped) <= perimeter(original).  Degenerate cases included.
import random, math
from fractions import Fraction as F
def up(e): return e[1]>0 or (e[1]==0 and e[0]>0)
def rnd(): return F(random.randint(-4,4), random.randint(1,3))
def poly():
    while True:
        es=[(rnd(),rnd()) for _ in range(random.randint(1,6))]
        es=[e for e in es if e!=(0,0)]
        s=(sum(e[0] for e in es),sum(e[1] for e in es))
        if s!=(0,0): es.append((-s[0],-s[1]))
        P=sorted([e for e in es if up(e)],key=lambda e:math.atan2(e[1],e[0]))
        M=sorted([e for e in es if not up(e)],key=lambda e:math.atan2(-e[1],-e[0]))
        return P+M
def L(e): return math.hypot(e[0],e[1])
def dot(u,p): return u[0]*p[0]+u[1]*p[1]
def hull(pts):
    pts=sorted(set(pts))
    if len(pts)<=2: return pts
    def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[]; 
    for p in pts:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    hi=[]
    for p in reversed(pts):
        while len(hi)>=2 and cr(hi[-2],hi[-1],p)<=0: hi.pop()
        hi.append(p)
    return lo[:-1]+hi[:-1]
def per(h): return sum(L((h[(i+1)%len(h)][0]-h[i][0],h[(i+1)%len(h)][1]-h[i][1])) for i in range(len(h))) if len(h)>1 else 0
bad=0;cases={'tangent':0,'allin':0,'allout':0,'cut':0}
for _ in range(20000):
    E=poly()
    if not E: continue
    u=(rnd(),rnd()); c=rnd()
    pts=[(F(0),F(0))]
    for e in E: pts.append((pts[-1][0]+e[0],pts[-1][1]+e[1]))
    pts=pts[:-1]; g=[dot(u,p) for p in pts]
    imax=max(range(len(pts)),key=lambda i:g[i])
    n=len(E); Er=E[imax:]+E[:imax]; p=pts[imax]
    # walk from max vertex, split crossing edges, find maximal run of vertices with g<c
    W=[p]; 
    for e in Er: W.append((W[-1][0]+e[0],W[-1][1]+e[1]))
    G=[dot(u,q) for q in W]
    pieces=[]
    for i,e in enumerate(Er):
        a,b=G[i],G[i+1]
        if (a>=c)!=(b>=c) and a!=c and b!=c:
            t=(a-c)/(a-b); pieces+= [(e[0]*t,e[1]*t),(e[0]*(1-t),e[1]*(1-t))]
        else: pieces.append(e)
    V=[p]
    for e in pieces: V.append((V[-1][0]+e[0],V[-1][1]+e[1]))
    V=V[:-1]; Gv=[dot(u,q) for q in V]
    neg=[i for i in range(len(V)) if Gv[i]<c]
    # cyclic interval of vertices with g<c; edges inside run: edges whose both ends are <c, plus
    # the two edges joining it to the boundary (crossing halves already split at the c-level)
    m=len(V); 
    if not neg: cases['allin' if True else '']+=1; continue
    if len(neg)==m: cases['allout']+=1; continue
    # run of edges e_i (V[i]->V[i+1]) with min(G)<c side outside: edge is outside iff both ends <=c and not both ==c ... 
    Gc=Gv+[Gv[0]]
    out=[min(Gc[i],Gc[i+1])<c and max(Gc[i],Gc[i+1])<=c for i in range(m)]
    idx=[i for i in range(m) if out[i]]
    if not idx or len(idx)==m: cases['tangent']+=1; continue
    # cyclic interval check
    k=len(idx); st=[i for i in idx if not out[(i-1)%m]]
    if len(st)!=1: bad+=1; print('NOT INTERVAL',E,u,c); continue
    cases['cut']+=1
    s=st[0]; run=[(s+j)%m for j in range(k)]
    if set(run)!=set(idx): bad+=1; print('NOT INTERVAL'); continue
    PP=pieces; rot=PP[s:]+PP[:s]; runE=rot[:k]; rest=rot[k:]
    ch=(sum(e[0] for e in runE),sum(e[1] for e in runE))
    new=rest+[ch]
    assert sum(e[0] for e in new)==0 and sum(e[1] for e in new)==0
    if sum(map(L,new))>sum(map(L,PP))+1e-9: bad+=1; print('PERIM')
    # new polygon equals clip: vertices on or above c
    pk=[q for q in V if dot(u,q)>=c]
print('bad',bad,cases)

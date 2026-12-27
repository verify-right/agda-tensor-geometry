"""Straightening of polytabloids over Q (exact).  Checks, for small shapes:
(i) standard polytabloids are independent, (ii) every e_t lies in their span,
(iii) the Garnir relation at the first row descent of a column-standard t
expresses e_t through tableaux strictly smaller in the order ROWLEX below."""
from itertools import permutations, product
from fractions import Fraction

def shape_cells(sh): return [(i,j) for i,r in enumerate(sh) for j in range(r)]
def sgn(p):
    s=1; p=list(p)
    for i in range(len(p)):
        while p[i]!=i:
            j=p[i]; p[i],p[j]=p[j],p[i]; s=-s
    return s
def tableaux(sh):
    cs=shape_cells(sh)
    for p in permutations(range(1,len(cs)+1)): yield dict(zip(cs,p))
def key(t): return tuple(sorted(t.items()))
def tabloid(sh,t): return tuple(frozenset(t[(i,j)] for j in range(r)) for i,r in enumerate(sh))
def colgroup(sh,t):
    cols=[[(i,j) for i in range(len(sh)) if sh[i]>j] for j in range(sh[0])]
    for choice in product(*[list(permutations(c)) for c in cols]):
        u=dict(t); s=1
        for c,pc in zip(cols,choice):
            for a,b in zip(c,pc): u[a]=t[b]
            s*=sgn([c.index(b) for b in pc])
        yield s,u
def poly(sh,t):
    d={}
    for s,u in colgroup(sh,t):
        k=tabloid(sh,u); d[k]=d.get(k,0)+s
    return d
def standard(sh,t):
    return all(t[(i,j)]<t[(i,j+1)] for (i,j) in t if (i,j+1) in t) and \
           all(t[(i,j)]<t[(i+1,j)] for (i,j) in t if (i+1,j) in t)
def colsort(sh,t):
    """column-standardise; return (sign, tableau): e_t = sign * e_result"""
    u=dict(t); s=1
    for j in range(sh[0]):
        c=[(i,j) for i in range(len(sh)) if sh[i]>j]
        v=[t[x] for x in c]; sv=sorted(v)
        s*=sgn([sv.index(x) for x in v])
        for x,y in zip(c,sv): u[x]=y
    return s,u
def rank_solve(vecs,target=None):
    keys=sorted({k for v in vecs for k in v}|set(target or {}),key=repr)
    rows=[[Fraction(v.get(k,0)) for k in keys] for v in vecs]
    def rk(rs):
        rs=[r[:] for r in rs]; r=0
        for c in range(len(keys)):
            p=next((i for i in range(r,len(rs)) if rs[i][c]!=0),None)
            if p is None: continue
            rs[r],rs[p]=rs[p],rs[r]
            rs[r]=[x/rs[r][c] for x in rs[r]]
            for i in range(len(rs)):
                if i!=r and rs[i][c]!=0:
                    f=rs[i][c]; rs[i]=[a-f*b for a,b in zip(rs[i],rs[r])]
            r+=1
        return r
    return rk(rows), (rk(rows+[[Fraction(target.get(k,0)) for k in keys]]) if target is not None else None)
def rowdesc(sh,t):
    for i in range(len(sh)):
        for j in range(sh[i]-1):
            if t[(i,j)]>t[(i,j+1)]: return (i,j)
def garnir(sh,t):
    """t column-standard with row descent (i,j): returns [(sign,t')], t itself first"""
    i,j=rowdesc(sh,t)
    A=[(r,j) for r in range(i,len(sh)) if sh[r]>j]
    B=[(r,j+1) for r in range(0,i+1)]
    pos=A+B; vals=[t[x] for x in pos]; out=[]
    for pv in permutations(vals):
        if all(pv[a]<pv[a+1] for a in range(len(A)-1)) and \
           all(pv[len(A)+b]<pv[len(A)+b+1] for b in range(len(B)-1)):
            u=dict(t)
            for x,v in zip(pos,pv): u[x]=v
            out.append((sgn([vals.index(v) for v in pv]),u))
    return out
def rowlex(sh,t):
    """row index of the entries 1,2,...,n (bigger = more entries in lower rows early)"""
    inv={v:c[0] for c,v in t.items()}
    return tuple(inv[v] for v in sorted(inv))
def ncoldesc(sh,t): return sum(t[(i,j)]>t[(i+1,j)] for (i,j) in t if (i+1,j) in t)

for sh in [(2,1),(2,2),(3,1),(3,2),(2,2,1)]:
    ts=list(tableaux(sh)); std=[t for t in ts if standard(sh,t)]
    ps=[poly(sh,t) for t in std]
    r,_=rank_solve(ps)
    ok_span=all(rank_solve(ps,poly(sh,t))[1]==r for t in ts)
    # Garnir check
    bad=0; tot=0
    for t in ts:
        s,u=colsort(sh,t)
        if standard(sh,u): continue
        rel=garnir(sh,u)
        # relation holds: sum sign e_t' = 0
        tot_v={}
        for sg,v in rel:
            for k,c in poly(sh,v).items(): tot_v[k]=tot_v.get(k,0)+sg*c
        assert all(c==0 for c in tot_v.values())
        for sg,v in rel:
            if v==u: continue
            s2,w=colsort(sh,v); tot+=1
            if not rowlex(sh,w)>rowlex(sh,u): bad+=1
    print(sh,"standard",len(std),"rank",r,"span",ok_span,"garnir terms",tot,"not rowlex-greater",bad)

def colread(sh,t):  # columns read left to right, each bottom up
    return tuple(t[(i,j)] for j in range(sh[0]) for i in reversed(range(len(sh))) if sh[i]>j)
def rowread(sh,t):
    return tuple(t[(i,j)] for i in range(len(sh)) for j in range(sh[i]))
def revrow(sh,t): return tuple(t[(i,j)] for i in reversed(range(len(sh))) for j in range(sh[i]))
def dom(sh,t):  # tabloid dominance vector: count entries <=k in rows<=i
    n=sum(sh); return tuple(sum(1 for c,v in t.items() if c[0]<=i and v<=k) for i in range(len(sh)) for k in range(1,n+1))
ORD={"rowlex":rowlex,"colread":colread,"rowread":rowread,"revrow":revrow,"dom":dom,"coldesc":ncoldesc}
for sh in [(2,1),(2,2),(3,1),(3,2),(2,2,1)]:
    res={k:[0,0,0] for k in ORD}
    for t in tableaux(sh):
        s,u=colsort(sh,t)
        if standard(sh,u) or u!=t: continue
        for sg,v in garnir(sh,u):
            if v==u: continue
            _,w=colsort(sh,v)
            for k,f in ORD.items():
                a,b=f(sh,w),f(sh,u); res[k][0 if a<b else 1 if a>b else 2]+=1
    print(sh,res)

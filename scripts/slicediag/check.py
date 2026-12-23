# Brute force over F_2: min slice rank of Delta_d for d<=2 equals d (sums of s slices).
import itertools
def slices(d):
    vs=list(itertools.product([0,1],repeat=d)); ms=list(itertools.product([0,1],repeat=d*d))
    for ax in range(3):
        for f in vs:
            for g in ms:
                T=[[[0]*d for _ in range(d)] for _ in range(d)]
                for x in range(d):
                    for y in range(d):
                        for z in range(d):
                            i=(x,y,z); a=i[ax]; r=[i[k] for k in range(3) if k!=ax]
                            T[x][y][z]=f[a]&g[r[0]*d+r[1]]
                yield tuple(v for p in T for q in p for v in q)
def minrank(d):
    D=tuple(1 if x==y==z else 0 for x in range(d) for y in range(d) for z in range(d))
    S=set(slices(d)); reach={tuple([0]*d**3)}
    for s in range(d+2):
        if D in reach: return s
        reach={tuple(a^b for a,b in zip(r,t)) for r in reach for t in S}
for d in (1,2): print(d,minrank(d))

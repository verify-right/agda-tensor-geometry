"""Check X_m e_t = (col - row) e_t + sum over standard s with {s} strictly below {t}.

Exhaustive over all partitions of n <= 6, all standard t and all m.
Vectors are dictionaries from tabloids (tuple: entry -> row) to integers.
"""
from itertools import permutations, product

def partitions(n, mx=None):
    mx = mx or n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k): yield (k,) + r

def sgn(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))

def standard(cols, n):                      # tableaux: entry -> (row, col)
    def go(k, h, acc):
        if k == n: yield tuple(acc); return
        for c in range(len(cols)):
            if h[c] < cols[c] and (c == 0 or h[c - 1] > h[c]):
                h[c] += 1
                yield from go(k + 1, h, acc + [(h[c] - 1, c)])
                h[c] -= 1
    yield from go(0, [0] * len(cols), [])

def polytabloid(t, ncols):
    n = len(t); blocks = [[x for x in range(n) if t[x][1] == c] for c in range(ncols)]
    v = {}
    for ps in product(*[list(permutations(range(len(b)))) for b in blocks]):
        r = [0] * n; s = 1
        for b, p in zip(blocks, ps):
            s *= sgn(p)
            for i, x in enumerate(b): r[x] = t[b[p[i]]][0]
        v[tuple(r)] = v.get(tuple(r), 0) + s
    return v

def swap(v, i, m):
    out = {}
    for r, a in v.items():
        q = list(r); q[i], q[m] = q[m], q[i]; out[tuple(q)] = a
    return out

def add(v, w, k):
    for r, a in w.items():
        v[r] = v.get(r, 0) + k * a
        if v[r] == 0: del v[r]

def below(s, t, h):                         # s strictly dominated by t
    n = len(s)
    c = lambda u: [sum(u[x] <= r for x in range(i + 1)) for r in range(h) for i in range(n)]
    a, b = c(s), c(t)
    return a != b and all(x <= y for x, y in zip(a, b))

checked = 0
for n in range(1, 7):
    for cols in partitions(n):
        T = list(standard(cols, n)); E = {t: polytabloid(t, len(cols)) for t in T}
        tab = {t: tuple(p[0] for p in t) for t in T}
        for t in T:
            for m in range(n):
                v = {}
                for i in range(m): add(v, swap(E[t], i, m), 1)
                add(v, E[t], -(t[m][1] - t[m][0]))
                assert all(below(r, tab[t], cols[0]) for r in v)
                while v:                    # peel off a maximal tabloid
                    s = next(s for s in T if tab[s] in v
                             and not any(below(tab[s], r, cols[0]) for r in v))
                    assert below(tab[s], tab[t], cols[0])
                    add(v, E[s], -v[tab[s]])
                checked += 1
print("checked", checked, "pairs (t, m)")

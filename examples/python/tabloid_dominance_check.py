"""James LNM 682 Lemma 8.3: for a column-standard tableau t and c != id in its
column group, the tabloid {c t} is strictly below {t} in the dominance order:
{t'} <= {t} iff for all i, r: #{x <= i : row_{t'}(x) <= r} <= #{x <= i : row_t(x) <= r}.
Entries 0..n-1, rows 0.. (row 0 on top)."""
import itertools, sys

def cells(shape):
    return [(r, c) for r, l in enumerate(shape) for c in range(l)]

def count(rowof, r, i):
    return sum(1 for x in range(i + 1) if rowof[x] <= r)

def dom(rowa, rowb, n, nrows):  # a <= b
    return all(count(rowa, r, i) <= count(rowb, r, i)
               for i in range(n) for r in range(nrows))

def check(shape):
    cs = cells(shape); n = len(cs); nrows = len(shape)
    cols = {}
    for p in cs: cols.setdefault(p[1], []).append(p)
    total = 0
    for fill in itertools.permutations(range(n)):
        t = dict(zip(cs, fill))
        # column-standard: increasing down each column
        if any(t[(r, c)] > t[(r + 1, c)] for (r, c) in cs if (r + 1, c) in t):
            continue
        rowt = [None] * n
        for (r, c), e in t.items(): rowt[e] = r
        # column group: permute entries inside each column
        colentries = [[t[p] for p in ps] for ps in cols.values()]
        for perms in itertools.product(*[itertools.permutations(range(len(e))) for e in colentries]):
            rowc = [None] * n; ident = True
            for ents, pm, ps in zip(colentries, perms, cols.values()):
                for k, p in enumerate(ps):
                    rowc[ents[pm[k]]] = p[0]   # entry ents[pm[k]] now at position p
                    if pm[k] != k: ident = False
            if ident:
                assert rowc == rowt; continue
            assert rowc != rowt, (shape, t)
            assert dom(rowc, rowt, n, nrows) and not dom(rowt, rowc, n, nrows), (shape, t, rowc)
            total += 1
    return total

for s in [(2,1),(2,2),(3,1),(3,2),(2,2,1)]:
    print(s, "ok", check(s), "cases")

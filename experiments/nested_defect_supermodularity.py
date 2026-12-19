"""Is the nested defect Δ(S) = val(L'∧S) − val(L∧S) supermodular?
Exhaustive check on M3 (subspaces of F_2^2, rank) and on products of chains (divisor-type lattices).
Supermodular: Δx + Δy <= Δ(x∧y) + Δ(x∨y). Prints the number of violating (L, L', x, y)."""
import itertools

def m3():
    els = ['0', 'a', 'b', 'c', '1']
    rk = {'0': 0, 'a': 1, 'b': 1, 'c': 1, '1': 2}
    def meet(x, y):
        if x == y: return x
        if x == '1': return y
        if y == '1': return x
        return '0'
    def join(x, y):
        if x == y: return x
        if x == '0': return y
        if y == '0': return x
        return '1'
    return els, meet, join, lambda x: rk[x]

def chains(dims):
    els = list(itertools.product(*[range(d + 1) for d in dims]))
    return els, (lambda x, y: tuple(map(min, x, y))), (lambda x, y: tuple(map(max, x, y))), sum

def violations(lat):
    els, meet, join, val = lat
    leq = lambda x, y: meet(x, y) == x
    bad = []
    for lo in els:
        for lp in els:
            if not leq(lo, lp): continue
            D = lambda s: val(meet(lp, s)) - val(meet(lo, s))
            for x in els:
                for y in els:
                    if D(x) + D(y) > D(meet(x, y)) + D(join(x, y)):
                        bad.append((lo, lp, x, y))
    return bad

if __name__ == "__main__":
    b = violations(m3())
    print("M3:", len(b), "violations, e.g.", b[:1])
    for dims in [(3,), (2, 2), (2, 3), (1, 1, 1), (2, 2, 1)]:
        print("chains", dims, len(violations(chains(dims))), "violations")

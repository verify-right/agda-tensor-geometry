"""Finite checks of the Garnir belt relation and of the straightening algorithm.

A tableau is a tuple of k columns of length a with entries 0..ka-1. Its tensor has the coefficient
    V(T)(w) = prod_c eps(w(T_c0), ..., w(T_c,a-1))      at the word w in {0..a-1}^(ka),
where eps is the sign of a word (0 if a letter repeats). For columns A = A'+X, B = Y+B' with |X|+|Y| = a+1,
    sum_{(S,C)} sign(S,C) V(..., A'+S, C+B', ...) = 0,
summed over the splittings of X+Y into a subsequence S of length |X| and its complement C.
Checked for all tableaux with increasing columns and all words w (for (2,4): every 17th word):
  * the belt relation, with the sign convention of Arithmetic.BeltRelation;
  * every nonidentity term lowers sum(A), hence the weight sum_c (k-c) sum(T_c);
  * the recursive rewriting ends in standard tableaux and preserves V.
"""
from itertools import combinations, product


def eps(u):
    s = 1
    for i in range(len(u)):
        for j in range(i + 1, len(u)):
            if u[i] == u[j]:
                return 0
            if u[i] > u[j]:
                s = -s
    return s


def splits(p, z):
    """Signed splittings of z into p chosen entries and the rest; the identity splitting comes first."""
    if p == 0:
        return [(1, (), z)]
    if not z:
        return []
    x, r = z[0], z[1:]
    return ([(s, (x,) + a, b) for s, a, b in splits(p - 1, r)]
            + [((-1) ** p * s, a, (x,) + b) for s, a, b in splits(p, r)])


def V(T, w):
    r = 1
    for c in T:
        r *= eps([w[e] for e in c])
    return r


def weight(T):
    return sum((len(T) - c) * sum(col) for c, col in enumerate(T))


def redex(T):
    """First adjacent pair of columns and first row r with A_r > B_r, as (c, r)."""
    for c in range(len(T) - 1):
        for r in range(len(T[0])):
            if T[c][r] > T[c + 1][r]:
                return c, r
    return None


def belt(T, c, r):
    A, B = T[c], T[c + 1]
    return [(s, T[:c] + (A[:r] + S, C + B[r + 1:]) + T[c + 2:])
            for s, S, C in splits(len(A) - r, A[r:] + B[:r + 1])]


def straighten(T):
    s = 1
    for c in T:
        s *= eps(c)
    T = tuple(tuple(sorted(c)) for c in T)
    if redex(T) is None:
        return {T: s}, 0
    terms = belt(T, *redex(T))
    assert terms[0] == (1, T)
    out, depth = {}, 0
    for sg, U in terms[1:]:
        assert weight(U) < weight(T)
        sub, n = straighten(U)
        depth = max(depth, n + 1)
        for S, x in sub.items():
            out[S] = out.get(S, 0) - s * sg * x
    return {S: x for S, x in out.items() if x}, depth


def fillings(a, entries):
    if not entries:
        yield ()
        return
    for c in combinations(entries, a):
        for rest in fillings(a, tuple(e for e in entries if e not in c)):
            yield (c,) + rest


def check(a, k, stride=1):
    words = list(product(range(a), repeat=a * k))[::stride]
    n = depth = 0
    std, coeffs = set(), set()
    for T in fillings(a, tuple(range(a * k))):
        n += 1
        if redex(T) is None:
            std.add(T)
        else:
            terms = belt(T, *redex(T))
            assert all(sum(s * V(U, w) for s, U in terms) == 0 for w in words)
        comb, d = straighten(T)
        depth = max(depth, d)
        coeffs |= set(comb.values())
        assert all(redex(S) is None for S in comb)
        assert all(sum(x * V(S, w) for S, x in comb.items()) == V(T, w) for w in words)
    print(f"(a,k)=({a},{k}): {n} column-increasing fillings, {len(std)} standard, "
          f"depth <= {depth}, coefficients {sorted(coeffs)}")


if __name__ == "__main__":
    for a, k in [(2, 2), (2, 3), (3, 2)]:
        check(a, k)
    check(2, 4, stride=17)
    print("(2,2) [03|12] ->", straighten(((0, 3), (1, 2)))[0])
    print("(2,3) [45|23|01] ->", straighten(((4, 5), (2, 3), (0, 1)))[0])

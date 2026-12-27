# Height of block-diagonal sums followed by ONE 0/1 selector (Q3 U2/U3 height accounting).
# (a) the block-diagonal sum of N matrices of height <= h has height <= h (no growth with N);
# (b) composing with one injective selector keeps height <= h;
# (c) composing with an arbitrary selector costs at most log2(middle dimension) + 1.
import random
from fractions import Fraction
from math import ceil, log2

def ht(q):
    q = Fraction(q)
    return max(ceil(log2(q.denominator)) if q.denominator > 1 else 0, ceil(log2(abs(q))) if abs(q) > 1 else 0)

def mat_ht(M): return max((ht(x) for r in M for x in r), default=0)

def rand_dy(h):
    d = 2 ** random.randint(0, h)
    return Fraction(random.randint(-2 ** h, 2 ** h), d)

def blockdiag(Ms):
    R = sum(len(M) for M in Ms); C = sum(len(M[0]) for M in Ms)
    out = [[Fraction(0)] * C for _ in range(R)]
    r = c = 0
    for M in Ms:
        for i, row in enumerate(M):
            for j, x in enumerate(row): out[r + i][c + j] = x
        r += len(M); c += len(M[0])
    return out

def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

random.seed(1)
for _ in range(300):
    h = random.randint(2, 6); N = random.randint(1, 5)
    ws = [random.randint(1, 3) for _ in range(N)]
    Ms = [[[rand_dy(h) for _ in range(w)] for _ in range(2)] for w in ws]
    D = blockdiag(Ms)
    assert mat_ht(D) <= h
    cols = len(D[0])
    perm = list(range(cols)); random.shuffle(perm)
    inj = [[Fraction(1 if perm[k] == j else 0) for j in range(cols)] for k in range(cols)]
    assert mat_ht(mul(D, inj)) <= h
    f = [random.randrange(cols) for _ in range(cols)]
    sel = [[Fraction(1 if f[k] == j else 0) for j in range(cols)] for k in range(cols)]
    assert mat_ht(mul(D, sel)) <= h + ceil(log2(cols)) + 1
print("ok")

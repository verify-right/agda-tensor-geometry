"""Torsion order of coker A = product of nonzero invariant factors = gcd of the r x r minors, r = rank A.

Three computations on small integer matrices:
  product:  row and column elimination to Smith form;
  minors:   determinants of all r x r submatrices;
  torsion:  coker A = Z^(m-r) + T, so |coker A / N| = N^(m-r) |T| when N kills T, and
            |coker A / N| = N^m / |A (Z/N)^n| is found by listing the image modulo N.
N is the product found by elimination. The count is repeated with 2N: if N did not kill T, the two could differ.
"""
import itertools, random
from math import gcd, prod

def det(M):
    if not M: return 1
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j+1:] for r in M[1:]]) for j in range(len(M)))

def minors_gcd(A, m, n, k):
    return gcd(*(det([[A[i][j] for j in C] for i in R])
                 for R in itertools.combinations(range(m), k) for C in itertools.combinations(range(n), k)))

def rank(A, m, n):
    return max(k for k in range(min(m, n) + 1) if k == 0 or minors_gcd(A, m, n, k))

def smith(A):
    A = [r[:] for r in A]; out = []
    while A and A[0] and any(map(any, A)):
        while True:
            _, i, j = min((abs(x), i, j) for i, r in enumerate(A) for j, x in enumerate(r) if x)
            A[0], A[i] = A[i], A[0]
            for r in A: r[0], r[j] = r[j], r[0]
            p = A[0][0]
            for r in A[1:]:
                q = r[0] // p
                for k in range(len(r)): r[k] -= q * A[0][k]
            for k in range(1, len(A[0])):
                q = A[0][k] // p
                for r in A: r[k] -= q * r[0]
            if any(r[0] for r in A[1:]) or any(A[0][1:]): continue
            bad = next((r for r in A[1:] if any(x % p for x in r)), None)
            if bad is None: break
            A[0] = [x + y for x, y in zip(A[0], bad)]
        out.append(abs(p)); A = [r[1:] for r in A[1:]]
    return out

def torsion_by_count(A, m, n, r, N):
    image = {tuple(sum(a * x for a, x in zip(row, v)) % N for row in A)
             for v in itertools.product(range(N), repeat=n)}
    size = N ** m // len(image)
    assert size % N ** (m - r) == 0
    return size // N ** (m - r)

random.seed(1)
tested = counted = deficient = rectangular = nontrivial = 0
for _ in range(4000):
    m, n = random.randint(1, 3), random.randint(1, 3)
    A = [[random.randint(-4, 4) for _ in range(n)] for _ in range(m)]
    if random.random() < .4 and m > 1: A[-1] = [2 * x for x in A[0]]
    r, d = rank(A, m, n), smith(A)
    assert len(d) == r and all(b % a == 0 for a, b in zip(d, d[1:]))
    P = prod(d)
    assert P == minors_gcd(A, m, n, r), (A, d)
    tested += 1; deficient += r < min(m, n); rectangular += m != n; nontrivial += P > 1
    if (2 * P) ** n <= 5000:
        assert torsion_by_count(A, m, n, r, P) == torsion_by_count(A, m, n, r, 2 * P) == P, A
        counted += 1
print(f"{tested} matrices: product = gcd of r x r minors ({deficient} rank-deficient, {rectangular} rectangular, "
      f"{nontrivial} with torsion); {counted} also by counting the cokernel modulo N")

# The size of the minors must be the rank: here rank 1, and the only 2 x 2 minor is 0, but the torsion is Z/2.
A = [[2, 4], [4, 8]]
print("A =", A, "invariant factors", smith(A), "1x1 gcd", minors_gcd(A, 2, 2, 1), "2x2 gcd", minors_gcd(A, 2, 2, 2))

# Check (X (+) Z)^n ~ (+)_j C(n,j) (X^j (x) Z^(n-j)) on order-2 tensors (matrices, direct sum = block diagonal):
# the multisets of matrix entries agree (the isomorphism is a permutation of indices on every leg),
# and the leg sizes of the j-th block are dx^j dz^(n-j) (they vary with j, so the sum is heterogeneous).
import numpy as np, math
from collections import Counter
rng = np.random.default_rng(1)
def dsum(A,B):
    M = np.zeros((A.shape[0]+B.shape[0], A.shape[1]+B.shape[1]), dtype=int)
    M[:A.shape[0],:A.shape[1]] = A; M[A.shape[0]:,A.shape[1]:] = B; return M
def kpow(A,n):
    R = np.ones((1,1),dtype=int)
    for _ in range(n): R = np.kron(R,A)
    return R
X = rng.integers(-3,4,(2,3)); Z = rng.integers(-3,4,(3,2))
for n in range(0,5):
    lhs = kpow(dsum(X,Z),n)
    blocks = [np.kron(kpow(X,j),kpow(Z,n-j)) for j in range(n+1)]
    tot = sum(math.comb(n,j)*b.size for j,b in enumerate(blocks))
    shapes = [b.shape for b in blocks]
    cnt = Counter()
    for j,b in enumerate(blocks):
        for v in b.ravel(): cnt[int(v)] += math.comb(n,j)
    # entries of the direct sum power: nonzero entries must agree; zeros differ by padding, so compare nonzeros
    cl = Counter(int(v) for v in lhs.ravel() if v != 0); cb = Counter({k:v for k,v in cnt.items() if k != 0})
    assert cl == cb, n
    assert sum(math.comb(n,j) for j in range(n+1)) == 2**n
    # number of summands n+1 <= 2^b with b = ceil(log2(n+1)); copies M = max_j m_j m'_(n-j)
    print(n, shapes, "nonzero entries agree")

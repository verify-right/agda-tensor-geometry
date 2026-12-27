"""AR-9: F(B^{kron n}) <= m^n * max_w F(word) for the flattening rank F (subadditive on sums),
and the exact per-word bound rank(word) = prod rank(S_i)^{counts}; the factor m^n is not removable
in general by this argument (rank of B^n can reach m^n * word bound only up to dimension)."""
import itertools, numpy as np
rng = np.random.default_rng(2)
m, n = 3, 3
S = [rng.integers(0, 2, (2, 2)) for _ in range(m)]
B = sum(S)
def kr(ms):
    out = np.ones((1, 1), dtype=int)
    for x in ms: out = np.kron(out, x)
    return out
rk = np.linalg.matrix_rank
words = list(itertools.product(range(m), repeat=n))
c = max(rk(kr([S[i] for i in w])) for w in words)
assert rk(kr([B] * n)) <= m ** n * c
assert rk(kr([B] * n)) <= sum(rk(kr([S[i] for i in w])) for w in words)
print("ok", rk(kr([B] * n)), m ** n * c)

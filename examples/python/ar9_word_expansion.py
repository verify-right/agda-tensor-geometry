"""AR-9: (sum_i S_i)^{kron n} = sum over words w in [m]^n of kron(S_w); all words have length n,
counts w i = q_i*L_i + r_i with r_i <= L_i (L_i >= 1), flattening rank of a word <= prod rank(S_i)^{c_i}."""
import itertools, numpy as np
rng = np.random.default_rng(1)
m, n, L = 3, 4, [1, 2, 3]
S = [rng.integers(0, 3, (2, 2)) for _ in range(m)]
T = sum(S)
def kr(ms):
    out = np.ones((1, 1), dtype=int)
    for x in ms: out = np.kron(out, x)
    return out
lhs = kr([T] * n)
rhs = sum(kr([S[i] for i in w]) for w in itertools.product(range(m), repeat=n))
assert (lhs == rhs).all()
for w in itertools.product(range(m), repeat=n):
    assert len(w) == n
    for i in range(m):
        c = w.count(i); q, r = divmod(c, L[i]); assert c == q * L[i] + r and r <= L[i]
    # rank(kron) = product of ranks (flattening of a word is a Kronecker product)
    assert np.linalg.matrix_rank(kr([S[i] for i in w])) == np.prod([np.linalg.matrix_rank(S[i]) for i in w])
print("ok", m ** n, "words")

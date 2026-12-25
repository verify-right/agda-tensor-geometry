"""Sanity check: partial transpose Gamma on tensors T[i,j,i2,j2] (rows (i,j), cols (i2,j2)).
Checks Gamma is an involution fixing delta_{i i2} delta_{j j2}; that T = A + B with
rank_cut1 A <= R, rank_cut2 B <= R gives I = F + Gamma E with F = A, E = Gamma B;
and the slice bound 2R >= max(dX, dY) on the identity decomposition."""
import numpy as np
rng = np.random.default_rng(1)
def gamma(T): return T.transpose(0, 3, 2, 1)
def r1(T):
    a, b, c, d = T.shape; return np.linalg.matrix_rank(T.reshape(a*b, c*d))
def lowrank(m, n, R):
    L = rng.integers(-2, 3, (m*n, R)); Rr = rng.integers(-2, 3, (R, m*n))
    return (L @ Rr).reshape(m, n, m, n)
m, n, R = 3, 2, 2
delta = np.einsum('ik,jl->ijkl', np.eye(m), np.eye(n))
assert (gamma(gamma(delta)) == delta).all() and (gamma(delta) == delta).all()
for _ in range(100):
    A = lowrank(m, n, R); B = gamma(lowrank(m, n, R)); T = A + B
    F, E = A, gamma(B)
    assert (T == F + gamma(E)).all() and r1(F) <= R and r1(E) <= R
    assert (gamma(T) == gamma(A) + gamma(B)).all()
# slice bound: I = F + Gamma E  =>  fixing j=j2=y gives I_m = F_y + E_y, so m <= 2R
for R_ in range(1, 4):
    for _ in range(200):
        F = lowrank(m, n, R_); E = lowrank(m, n, R_)
        T = F + gamma(E)
        if (T == delta).all():
            assert 2*R_ >= max(m, n)
for y in range(n):
    assert np.linalg.matrix_rank(delta[:, y, :, y]) == m
print("ok")

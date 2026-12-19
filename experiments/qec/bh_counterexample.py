"""atg_11 §5: two chain-isomorphic square-zero operators on F_2^4 with different single-sector distances.
delta_c = E_{0,1} (rank 1, canonical form with H=2, L=1); J = all-ones 4x4 (J^2 = 4J = 0 over F_2).
Single-sector code: logical space ker(delta)/im(delta), distance = min weight of ker(delta) \\ im(delta)."""
import itertools
def mat_vec(M, v): return tuple(sum(M[i][j]*v[j] for j in range(4)) % 2 for i in range(4))
def mat_mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(4)) % 2 for j in range(4)] for i in range(4)]
vecs = list(itertools.product((0,1), repeat=4))
def code(M):
    ker = [v for v in vecs if mat_vec(M, v) == (0,0,0,0)]
    im = {mat_vec(M, v) for v in vecs}
    k = (len(ker).bit_length()-1) - (len(im).bit_length()-1)
    d = min(sum(v) for v in ker if v not in im)
    return k, d
Dc = [[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]
J = [[1]*4 for _ in range(4)]
print("square zero:", mat_mul(Dc,Dc)==[[0]*4]*4, mat_mul(J,J)==[[0]*4]*4)
print("delta_c [[n,k,d]] = [[4,%d,%d]]" % code(Dc), " J [[n,k,d]] = [[4,%d,%d]]" % code(J))
# find an invertible U with U^-1 J U = Dc, i.e. J U = U Dc
for flat in itertools.product((0,1), repeat=16):
    U = [list(flat[4*i:4*i+4]) for i in range(4)]
    if mat_mul(J, U) == mat_mul(U, Dc):
        # invertible over F_2: determinant via elimination
        M = [r[:] for r in U]; rk = 0
        for c in range(4):
            p = next((r for r in range(rk,4) if M[r][c]), None)
            if p is None: continue
            M[rk], M[p] = M[p], M[rk]
            for r in range(4):
                if r != rk and M[r][c]: M[r] = [(a+b)%2 for a,b in zip(M[r], M[rk])]
            rk += 1
        if rk == 4: print("conjugator U =", U); break

# [[3,1,1]] single-sector code and its homological product [[9,1,1]] (char 2: ∂ = δ⊗I + I⊗δ)
import numpy as np
def code_n(M):
    n = len(M); M = np.array(M) % 2
    vs = [np.array(v) for v in itertools.product((0,1), repeat=n)]
    ker = [v for v in vs if not (M @ v % 2).any()]
    im = {tuple(M @ v % 2) for v in vs}
    k = int(np.log2(len(ker))) - int(np.log2(len(im)))
    d = min(int(v.sum()) for v in ker if tuple(v) not in im) if k > 0 else None
    return n, k, d
d3 = [[0,1,0],[0,0,0],[0,0,0]]
I3 = np.eye(3, dtype=int)
prod = (np.kron(d3, I3) + np.kron(I3, d3)) % 2
print("single sector", code_n(d3), " product", code_n(prod.tolist()), " square zero:", not ((prod @ prod) % 2).any())

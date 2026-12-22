#!/usr/bin/env python3
"""Group-by-site flattening-rank price over Q (multiplicative carrier, positive naturals).

  price(y, T) = prod_{s in {a,a',b,b'}} rk( T_{G_s | rest} ),   G_s = legs placed at site s,
  taken as 1 when T = 0 or G_s is empty.
Tests, on random small tensors over Q (exact Fraction elimination): kept (mono under legwise restriction),
power, mul (legwise kron, nonzero factors), shared (copy law, charge(m) = (m+1)^4),
push (adjoin a leg of dimension 1), the wire inequalities, and the single-leg model's failure of
`shared` for a placement with many leaves.  Run: python3 site_rank_price.py"""
import itertools, random, sys
from fractions import Fraction

SITES = ['a', "a'", 'b', "b'"]

def rank(M):
    A = [list(r) for r in M]; rk = 0
    for c in range(len(A[0]) if A else 0):
        p = next((r for r in range(rk, len(A)) if A[r][c] != 0), None)
        if p is None: continue
        A[rk], A[p] = A[p], A[rk]
        for r in range(rk+1, len(A)):
            f = A[r][c] / A[rk][c]
            A[r] = [x - f*z for x, z in zip(A[r], A[rk])]
        rk += 1
    return rk

def flat(T, G):
    """T: dict idx->Fraction with shape; returns matrix rows=G legs."""
    shape, data = T
    n = len(shape)
    R = [i for i in range(n) if i not in G]
    rows = list(itertools.product(*[range(shape[i]) for i in G]))
    cols = list(itertools.product(*[range(shape[i]) for i in R]))
    def at(r, c):
        idx = [0]*n
        for i, x in zip(G, r): idx[i] = x
        for i, x in zip(R, c): idx[i] = x
        return data[tuple(idx)]
    return [[at(r, c) for c in cols] for r in rows]

def is_zero(T): return all(v == 0 for v in T[1].values())

def price(y, T):
    if is_zero(T): return 1
    p = 1
    for s in SITES:
        G = [i for i, t in enumerate(y) if t == s]
        if G: p *= rank(flat(T, G))
    return p

def rand_tensor(shape, density=0.6):
    data = {}
    for idx in itertools.product(*[range(d) for d in shape]):
        data[idx] = Fraction(random.randint(-2, 2)) if random.random() < density else Fraction(0)
    return (tuple(shape), data)

def act(T, Ms):
    shape, data = T
    n = len(shape)
    out_shape = tuple(len(M) for M in Ms)
    out = {}
    for oidx in itertools.product(*[range(d) for d in out_shape]):
        s = Fraction(0)
        for iidx in itertools.product(*[range(d) for d in shape]):
            t = data[iidx]
            if t == 0: continue
            for k in range(n): t *= Ms[k][oidx[k]][iidx[k]]
            s += t
        out[oidx] = s
    return (out_shape, out)

def kron(S, T):
    n = len(S[0])
    shape = tuple(S[0][k]*T[0][k] for k in range(n))
    out = {}
    for idx in itertools.product(*[range(d) for d in shape]):
        si = tuple(idx[k] // T[0][k] for k in range(n)); ti = tuple(idx[k] % T[0][k] for k in range(n))
        out[idx] = S[1][si] * T[1][ti]
    return (shape, out)

def copy(T, N):
    """<N> (x) T, <N> = sum_i e_i^{(x) legs}."""
    n = len(T[0])
    U = ((N,)*n, {idx: Fraction(1 if len(set(idx)) == 1 else 0) for idx in itertools.product(range(N), repeat=n)})
    return kron(U, T)

def eye_pair(d, i, j, n=5):
    shape = [1]*n; shape[i] = shape[j] = d
    data = {idx: Fraction(0) for idx in itertools.product(*[range(x) for x in shape])}
    for x in range(d):
        idx = [0]*n; idx[i] = idx[j] = x; data[tuple(idx)] = Fraction(1)
    return (tuple(shape), data)

fails = []
def check(name, c):
    if not c: fails.append(name); print("FAIL", name)

def rand_mat(r, c): return [[Fraction(random.randint(-2, 2)) for _ in range(c)] for _ in range(r)]

random.seed(7)
PL = [['a', "a'", 'b', "b'"], ['a', "a'", 'b', "b'", 'O'], ['O', 'a', "a'", 'b', "b'"],
      ['a', 'a', 'b', "b'"], ['a', 'O', 'b', 'a']]
for trial in range(40):
    y = random.choice(PL); n = len(y)
    shape = [random.randint(1, 3) for _ in range(n)]
    T = rand_tensor(shape)
    if is_zero(T): continue
    # kept: restriction
    Ms = [rand_mat(random.randint(1, 3), shape[k]) for k in range(n)]
    S = act(T, Ms)
    if not is_zero(S): check("kept", price(y, S) <= price(y, T))
    # respect: trivial; power k=2 (small)
    if n <= 4 and all(d <= 2 for d in shape):
        P = kron(T, T); check("power", price(y, P) == price(y, T)**2)
    # mul
    shape2 = [random.randint(1, 2) for _ in range(n)]
    U = rand_tensor(shape2)
    if not is_zero(U) and all(d*e <= 4 for d, e in zip(shape, shape2)) and n <= 4:
        check("mul", price(y, kron(T, U)) == price(y, T)*price(y, U))
    # shared: <(m+1)^s> (x) T, s = n-1 ; charge(B s m) = (B+1)^4 with B+1 = (m+1)^s
    if n <= 3 and all(d <= 2 for d in shape):
        m = 1; N = (m+1)**(n-1)
        if N <= 4: check("shared", price(y, copy(T, N)) <= price(y, T) * N**4)
    # push: adjoin singleton leg at end with O
    shape5 = tuple(shape) + (1,)
    T5 = (shape5, {idx + (0,): v for idx, v in T[1].items()})
    if n == 4:
        check("push-end", price(y + ['O'], T5) == price(y, T))
        T5f = ((1,) + tuple(shape), {(0,) + idx: v for idx, v in T[1].items()})
        check("push-front", price(['O'] + y, T5f) == price(y, T))

# wire inequalities (Eto Def 3.2 wire law, distances 1 and 2)
for q in (2, 3, 4):
    last5 = ['a', "a'", 'b', "b'", 'O']; first5 = ['O', 'a', "a'", 'b', "b'"]
    check("spoke", price(first5, eye_pair(q, 0, 1)) == q)
    check("leg", price(last5, eye_pair(q, 0, 4)) == q)
    check("pair", price(last5, eye_pair(q, 0, 1)) == q*q)   # 2 * unit q on alphabet q, i.e. unit(q)^2
# square C at y4: product of q four times; C all nonzero entries
def square(C):
    q = len(C); shape = (q, q, q, q)
    data = {idx: Fraction(0) for idx in itertools.product(range(q), repeat=4)}
    for h in range(q):
        for k in range(q): data[(h, h, k, k)] = C[h][k]
    return (shape, data)
for q in (1, 2, 3):
    C = [[Fraction(random.choice([1, 2, 3, -1])) for _ in range(q)] for _ in range(q)]
    check("value", price(['a', "a'", 'b', "b'"], square(C)) == q**4)

# single-leg model: shared fails with many leaves.  s+1 legs all leaves, N = 2^s, rank factor N per leaf.
def single(y, T): return 1 if is_zero(T) else __import__('math').prod(rank(flat(T, [i])) for i in range(len(y)))
for n in (2, 3):
    T = rand_tensor([1]*n); T[1][(0,)*n] = Fraction(1)
    N = 2**(n-1); c = copy(T, N)
    print("single-leg copy factor", n, single([0]*n, c) // single([0]*n, T), "= N^n =", N**n)
print("FAILS:", fails); sys.exit(1 if fails else 0)

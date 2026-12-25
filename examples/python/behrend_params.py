# Sanity check of the Behrend parameters: s digits, base 2^s, digits < 2^(s-1).
# For k >= 1, s >= 4k: M = 1 + s*(2^(s-1)-1)^2 satisfies M^k <= 2^(s*s - k*s).
for k in range(1, 8):
    for s in range(4 * k, 4 * k + 6):
        H = 2 ** (s - 1)
        M = 1 + s * (H - 1) ** 2
        assert M ** k <= 2 ** (s * s - k * s), (k, s)
        assert M <= s * H * H <= 2 ** (3 * s - 2)
print("ok")
# brute-force: digitwise AP-freeness on a sphere (s=3, base 8, digits<4)
import itertools
s = 3; H = 4; B = 8
pts = list(itertools.product(range(H), repeat=s))
val = lambda p: sum(d * B ** i for i, d in enumerate(p))
from collections import defaultdict
cl = defaultdict(list)
for p in pts: cl[sum(d * d for d in p)].append(val(p))
for k, v in cl.items():
    S = set(v)
    for a in v:
        for b in v:
            if (a + b) % 2 == 0 and (a + b) // 2 in S: assert a == b
print("sphere classes AP-free")

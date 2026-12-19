"""Report claim F3 (plan/reports/abs_shtuka/abelian_framed_bicats.md): the Tor_1 term of the paper's
Kuenneth theorem (Thm 6.1) is, over Z, "already computed" by ATG's layer-length function
  trunc_k(type) = sum_i min(k, v_p(d_i)).

Checked here by brute force on finite abelian groups M = (+)_i Z/d_i, for the coefficient module Z/p^k:

  (a) length_p Tor_1(Z/p^k, M)  =  sum_i min(k, v_p(d_i))
  (b) length_p (M (x) Z/p^k)    =  sum_i min(k, v_p(d_i))

so the two agree. Tor_1(Z/p^k, Z/d) = ker(Z/d --p^k--> Z/d) and (Z/d) (x) Z/p^k = Z/d / p^k(Z/d),
both of order gcd(p^k, d). Cardinalities are computed by enumeration, not by the formula.
"""
from math import gcd

def v_p(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

def tor1_size(d, p, k):            # |ker(Z/d --p^k--> Z/d)|
    q = p ** k
    return sum(1 for x in range(d) if (q * x) % d == 0)

def tensor_size(d, p, k):          # |(Z/d) / p^k (Z/d)|
    q = p ** k
    image = {(q * x) % d for x in range(d)}
    return d // len(image)

bad = []
for p in (2, 3, 5):
    for k in range(0, 5):
        for d in range(1, 65):
            predicted = min(k, v_p(d, p))
            t1, t2 = tor1_size(d, p, k), tensor_size(d, p, k)
            if t1 != p ** predicted or t2 != p ** predicted:
                bad.append((p, k, d, t1, t2, predicted))
print("cyclic factors checked:", 3 * 5 * 64, "| mismatches:", len(bad))
assert not bad, bad[:5]

# Sums over invariant-factor chains d_1 | d_2 | ... (Smith forms over Z).
chains = [(2, 4, 8), (1, 6, 12), (3, 9, 18), (2, 2, 20), (1, 1, 1), (5, 10, 40)]
print("\nchain            p  k  sum_i min(k,v_p(d_i))  log_p|Tor_1|  log_p|M (x) Z/p^k|")
for ch in chains:
    for p in (2, 3, 5):
        for k in (1, 2, 3):
            s = sum(min(k, v_p(d, p)) for d in ch)
            t1 = sum(round(tor1_size(d, p, k) ** 0 * 0 + __import__("math").log(tor1_size(d, p, k), p)) for d in ch)
            t2 = sum(round(__import__("math").log(tensor_size(d, p, k), p)) for d in ch)
            assert s == t1 == t2, (ch, p, k, s, t1, t2)
            if p == 2 and k == 2:
                print(f"{str(ch):16} {p}  {k}  {s:>20}  {t1:>12}  {t2:>18}")
print("\nAll agree: over Z the Tor_1 length, the layer length of the tensor product, and")
print("sum_i min(k, v_p(d_i)) are the same number. The agreement is special to cyclic")
print("factors with a one-step free resolution 0 -> Z --d--> Z -> Z/d -> 0; it is NOT a")
print("general identity Tor_1 = M (x) N.")

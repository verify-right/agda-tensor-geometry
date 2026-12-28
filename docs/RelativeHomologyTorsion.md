# Torsion of relative homology and determinantal gcds

## The question

A finite simplicial complex K with subcomplex L has integer matrices of boundary maps between the faces of K outside
L. How large is the torsion subgroup of H_i(K,L)? The answer uses one matrix only:

    |Tor H_i(K,L)| = gcd of the r×r minors of ∂_{i+1},   r = rank ∂_{i+1}.

## Why

    C_{i+1} ──Q──▶ C_i ──P──▶ C_{i−1},      P·Q = 0,      H_i = ker P / im Q.

Take x in C_i with (k+1)·x = Q·y. Then (k+1)·P·x = P·Q·y = 0. The group C_{i−1} is free, so P·x = 0. Every torsion
class of coker Q = C_i / im Q is therefore a cycle, and

    Tor H_i = Tor(coker Q).

The Smith normal form gives |Tor(coker Q)| as the product of the invariant factors, which is the gcd of the r×r
minors ([Stanley, Theorem 2.4](https://arxiv.org/abs/1602.00166)). No splitting of coker Q is needed.

## Example

The six-vertex projective plane has faces 012, 013, 024, 035, 045, 125, 134, 145, 234, 235. Its matrix from
triangles to edges is 15×10 of rank 10. The gcd of the 10×10 minors is 2, so H_1 = ℤ/2.
[Scala program](../examples/scala/RelativeHomologyTorsion.scala).

## Paired torsion

Fix i and a set I of i-simplices. Let K_I consist of I and all faces of dimension below i. Let K_{E∖I} be the same with
the i-simplices outside I. Then

| group | matrix |
|---|---|
| H_{i−1}(K_I) | columns I of ∂_i |
| H_i(K^{(i+1)}, K_{E∖I}) | rows I of ∂_{i+1} |

These are the two torsion factors in
[Tomov, Theorem 6.1](https://hexagonmath.org/pdf/2612.06018v1).

## The gcd formula (6.1)

Give each i-simplex e a weight w_e and put P(x) = ∂_i diag(w_e x_e) ∂_{i+1}. Let D_j be the gcd of all coefficients
of all j×j minors of P(x). Cauchy–Binet writes the minor with rows R and columns C as

    Σ_{|I| = j}  det A_{R,I} · (∏_{e∈I} w_e x_e) · det B_{C,I},      A = ∂_i,  B = ∂_{i+1}ᵗ.

Different I give different monomials, so the coefficients are these products. Taking the gcd over R and C first gives

    D_j = gcd_I  ∏_{e∈I} |w_e| · gcd_R |det A_{R,I}| · gcd_C |det B_{C,I}|.

A set I whose columns are dependent in A or in B contributes 0. For an independent I the two gcds are the torsion
orders of the previous section.

A minor with rows R and columns C is the full minor of the problem with the rows R of A and C of B. So the case of two
matrices with j rows suffices, and A and B need not have equally many rows.

## Restriction to the diagonal (6.2)

Put T_w = Σ_e w_e a_e ⊗ ε_e ⊗ b_e, where a_e and b_e are the columns of A and B. Then p ∤ D_j exactly when T_w
restricts to the unit diagonal tensor Δ_j over ℤ/p^h (h ≥ 1), and exactly when it does over ℤ_(p).

* p ∤ D_j gives I, R, C with p ∤ ∏w_e · det A_{R,I} · det B_{C,I}. All three factors are units, so
  (A_{R,I}⁻¹, diag(w_e⁻¹), B_{C,I}⁻¹), composed with the coordinate selections, maps T_w to Δ_j.
* Given a restriction, summing the middle index gives A′ diag(m) B′ᵗ = identity of size j, with A′, B′ obtained
  from A, B and m from w. Cauchy–Binet writes its determinant 1 as a sum, so some term is prime to p. Expanding that
  term by Cauchy–Binet again gives I, R, C as above.

The second step uses only that p is prime and does not divide 1, so it holds over ℤ/p^h, which is not a domain.

## Formal statements

| statement | declaration |
|---|---|
| Tor(ker P / im Q) has the order of Tor(coker Q) | `Arithmetic.HomologyTorsion.homology-torsion` |
| relative chains are integer vectors | `Arithmetic.RelativeSimplicialHomology.Pair.coordinates` |
| \|Tor H_i(K,L)\| is a determinantal gcd | `Pair.relative-torsion`, `Pair.torsion-by-minors` |
| the two paired factors | `Arithmetic.PairedSimplicialTorsion.Paired.lower-torsion`, `upper-torsion` |
| D_j for two integer matrices | `Arithmetic.PairedContentFormula.Content.content-formula`, `independent-formula` |
| (6.1) | `Arithmetic.PairedTorsionFormula.Formula.paired-torsion` |
| (6.2) over ℤ/p^h | `Arithmetic.PairedContentModular.content-restricts`, `restricts-content` |
| (6.2) over ℤ_(p) | `Arithmetic.PairedContentLocal.content-restricts`, `restricts-content` |

K and L need decidable face membership. L need not lie in K. In (6.1) and (6.2) the weights are arbitrary integers.
[Scala program](../examples/scala/PairedContentFormula.scala) checks both formulas on one instance.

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

## Formal statements

| statement | declaration |
|---|---|
| Tor(ker P / im Q) has the order of Tor(coker Q) | `Arithmetic.HomologyTorsion.homology-torsion` |
| relative chains are integer vectors | `Arithmetic.RelativeSimplicialHomology.Pair.coordinates` |
| \|Tor H_i(K,L)\| is a determinantal gcd | `Pair.relative-torsion`, `Pair.torsion-by-minors` |
| the two paired factors | `Arithmetic.PairedSimplicialTorsion.Paired.lower-torsion`, `upper-torsion` |

K and L need decidable face membership. L need not lie in K.

The formula (6.1) of Theorem 6.1, which takes the gcd over I of these factors times the weights, is not proved.
[`Arithmetic.SymbolicMinorCoefficient.gcd-of-coefficients`](../src/Arithmetic/SymbolicMinorCoefficient.agda) gives it
for two matrices with the same number of rows. Applying it here needs zero rows to equalise ∂_i and ∂_{i+1}ᵗ, Bézout
gcds of the integer minor families, and the choice of the column sets I among all words.

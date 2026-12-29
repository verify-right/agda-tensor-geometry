# What can prices certify?

Write a monomial as a vector of natural exponents. Multiplication adds
vectors. A rule p ≤ q permits replacing p by q inside any product. A price
t assigns the linear value p·t to p. A valid price respects every rule.
Include 1 ≤ Xᵢ explicitly to require tᵢ ≥ 0.

## One comparison

[MonomialDuality.duality](../src/Arithmetic/MonomialDuality.agda) takes a
finite rule list and u,v. It returns a rational price with v·t < u·t, or a
derivation of c + Nu ≤ c + Nv for some positive integer N and natural
vector c. The same c appears on both sides, so it acts as a catalyst.
The functions complete and catalytic-sound prove the equivalence.
The latter uses only addition and order on rational prices. The same
derivation respects any real prices by elementary arithmetic.

[IntegralFarkas.clear](../src/Arithmetic/IntegralFarkas.agda) clears
denominators throughout a rational derivation. A negative constant in the
contradiction forces use of a reversed target. The resulting input batch
P ≤ Q satisfies P + Nv = Q + Nu. Adding Nu gives P + Nu ≤ P + Nv.
Thus P itself works, even when a smaller catalyst exists.

For example, xy ≤ xz implies y ≤ z at every valid price. Without x,
no positive power of y can reach a power of z, even with 1 ≤ x,y,z.
A product containing neither x nor y has only predecessors containing
neither. [EssentialCatalyst](../examples/agda/EssentialCatalyst.agda)
checks this invariant. In the free ordered polynomial semiring the same
obstruction follows by mapping x,y to infinity and z to one in the extended
nonnegative reals with zero absorbing. Even finite scalar copies of z fail.

[MonomialPowers](../src/Arithmetic/MonomialPowers.agda) gives an exact
criterion for all queries in a presentation. Each single contextual
derivation w + x ≤ w + y must imply some positive-power comparison
jx ≤ jy. Necessity follows by cancelling w in prices. Sufficiency follows
by applying the criterion to the extracted derivation and multiplying
exponents. This criterion does not decide the property for a whole
presentation. Ordinary cancellation suffices.

## Several targets

[TropicalComparison.cover and balance-cover](../src/Arithmetic/TropicalComparison.agda)
characterize “at every valid price some listed inequality holds” by a
nonempty batch of targets balanced against a batch of rules. The winning
target can vary. For instance xy is bounded in price by the maximum of
x² and y², since their product is (xy)². Neither target works everywhere.
Applying this test separately to every left term decides comparison of
two finite maxima. Homogeneity allows simultaneous strict failures to be
scaled to gaps of at least one.

## Counting terms in ordinary sums

For a X^u against a sum of labelled terms X^vᵢ, choose natural counts bᵢ
of total n > 0. Check the two conditions

    aⁿ ∏ bᵢ^bᵢ ≤ nⁿ                 (0⁰ = 1)
    n u·t ≤ (Σ bᵢ vᵢ)·t            for every valid price t.

[MixtureComparison.mixture](../src/Arithmetic/MixtureComparison.agda)
produces a positive block size J and fixed catalyst c. For k a multiple
of J and N = kn, it proves the monomial comparison with counts kbᵢ
under c, and aᴺ ≤ (N+1)^r multinomial(kb), with r the list length.
The result includes the vacuous n = 0 case. Positive n and k give a
positive power. The count follows from [TypeScaling](../src/Arithmetic/TypeScaling.agda)
and [TypeCountingLower.lower-bound](../src/Arithmetic/TypeCountingLower.agda).
These are the two ingredients for retaining that type in the expanded
sum. Reassembly into a polynomial order is a separate step.

For 2X against 1 + X² choose one copy of each term. At power four there
are six balanced words and sixteen left copies. The sharper binary proof
gives 16 ≤ 5·6 and in general a factor N+1 at even block multiples.
See [BinaryComparison.binary](../src/Arithmetic/BinaryComparison.agda).

## Matrix interpretation

[MonomialRestriction.restrict](../src/Tensor/MonomialRestriction.agda)
assumes matrices over a nontrivial field on Fin q, positive ranks, rank
one for the empty product, multiplicative ranks, and restrictions for
the rules. Apply rank to the catalytic derivation, cancel its positive
factor and reflect the positive power. The resulting rank inequality
constructs a single-copy matrix restriction. A separating price need
not distinguish a particular assignment of matrices. Grouping tensor
legs into a matrix allows maps that may mix those legs.

## Further reading

The proofs above use the local constructive Farkas alternative.
For the broader comparison theorem see Tobias Fritz,
[Theorems 7.15 and 7.17](https://arxiv.org/pdf/2003.13835v5).
Those theorems impose power universality and address different spectral
and extension questions. [CatalyticSum](../src/Algebra/CatalyticSum.agda)
uses exact nonzero catalysts. The related Lean
[Order.IsCatalyticLe.add](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Algebra/Order/StrassenCatalytic.lean#L126)
permits additional rate slack.

## Polynomial targets with monomial premises

The following argument is a mathematical derivation. The
[Scala 2.13 example](../examples/scala/NumericalMonomials.scala)
implements finite elimination and checks the resulting row identities.
The whole algorithm has no Agda correctness proof yet.

Take a finite consistent list of inequalities A X^p ≤ B X^q with
positive integer coefficients and positive real variables. Let P,Q
be nonzero polynomials with natural coefficients. For any block length
n ≥ 1 the following procedure produces either a violation of P ≤ Q
or a nonzero polynomial catalyst C such that

    C Pⁿ ≤ C L R Qⁿ,

where L,R count the distinct monomials of Pⁿ,Qⁿ respectively.
The order is generated by the premises, natural scalar order and
monotone addition and multiplication. The loss is at most
(n+1)^(s+t) for s,t input terms. A successful block alone does not
prove the original universal inequality.

### Numerical elimination

Write tᵢ = log Xᵢ. A row is (p−q)·t ≤ log(B/A). Reverse every
proposed target strictly and test simultaneous feasibility.
Eliminate each variable by pairing every lower bound with every
upper bound, preserving rows independent of the variable. Use positive
integer cross-multipliers. A combined row is strict exactly when a
strict row occurs. Store its multiplicities and multiply the corresponding
integer powers on each side.

This projection is exact. Given a solution downstairs, take a midpoint
between the greatest lower and least upper endpoint when distinct.
Equality is allowed only for closed endpoints. For a one-sided interval
step past its finite endpoint by log 2, and use zero for an unrestricted
coordinate. Endpoints are rational combinations of integer logarithms.
Order them by clearing denominators and comparing integer products.
Thus a countervaluation can be represented by positive radicals.
The example detects feasibility but does not reconstruct these values.

A contradictory constant row without targets diagnoses inconsistent
premises. Otherwise at least one target occurs. Prime labels alone
would miss even 2 ≤ 3, since a formal price can assign more to 2 than
to 3. Treating constants as fixed product ratios also avoids normalizing
a strict affine failure to a unit gap.

### A finite substitute for minimax

For each term D of Pⁿ test the disjunction D ≤ R E over the terms E
of Qⁿ, including their coefficients. Simultaneous strict failure gives
Pⁿ ≥ D > Qⁿ. Otherwise replay a contradiction. Let A X^p ≤ B X^q
be the product of used premises and write D = a X^u. Let b X^v
be the product of k ≥ 1 selected targets R E. Elimination gives

    p + v = q + ku,       A b ≥ B a^k.

Multiplying the premise product by D^k and weakening its coefficient
therefore gives

    A X^p D^k ≤ A X^p b X^v ≤ A X^p (R Qⁿ)^k.

With Y = R Qⁿ multiply the catalyst A X^p by
Σ_{i=0}^{k−1} D^i Y^(k−1−i). The interior terms on the two sides
agree, leaving exactly the displayed power comparison. This is
CatalyticSum.root. Multiply the resulting catalysts for all left
terms and add their comparisons using CatalyticSum.combine.
This gives C Pⁿ ≤ C L R Qⁿ. No uniform winning term or compact price
domain is needed. The bound follows since a word type has at most
n+1 choices for each input multiplicity.

For a prescribed ratio (h+1)/h with h ≥ 1, use
[PolynomialFactor.absorb](../src/Arithmetic/PolynomialFactor.agda)
with degree s+t, slope 1 and parameter h−1 to find a block with
L R hⁿ ≤ (h+1)ⁿ. Thus a universal positive evaluation inequality
yields certificates at every rational tolerance. Conversely evaluate
those certificates at any fixed positive point, cancel C and take
positive roots. If P > Q, choose h > Q/(P−Q) for a contradiction.

If every variable has supplied derivations 1 ≤ Xᵢ ≤ Bᵢ, then
1 ≤ C ≤ C(B) and 1 ≤ Q. Iterating one block preserves C. At length
mn+r with 0 ≤ r < n this gives

    P^(mn+r) ≤ C(B) P(B)^(n−1) (L R)^m Q^(mn+r).

The prefactor is fixed after choosing n. For a stricter final tolerance
choose the block ratio strictly below it and absorb the prefactor by
Bernoulli's inequality. Without upper bounds the earlier xy example
prevents this step. With polynomial premises, the feasible log region
need not be polyhedral. For example X+Y ≥ 2 has a curved boundary.
Finite linear elimination then loses its justification.

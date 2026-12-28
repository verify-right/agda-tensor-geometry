# Why the first unequal digit determines node distance

Let p be prime and b ≥ 1. Write πᵇ = p. Represent an expression by b integer
coefficients in ascending powers of π. For b = 2 and p = 3, multiplication
by π sends (x,y) to (3y,x). The weight is min(2v₃(x), 2v₃(y) + 1), with
v₃(0) = ∞. Thus (3,1) has weight 1 and (3,3) has weight 2.

[RamifiedWeight](../src/Arithmetic/RamifiedWeight.agda) takes p = q + 2 and
b = k + 1. The weight of a vector is the minimum of bvₚ(xᵢ) + i.
Only the zero vector has infinite weight. Moving the last coefficient to
the front and multiplying it by p raises the weight by one.

[sum-weight](../src/Arithmetic/RamifiedSum.agda) proves that a sum has
the lower weight when no finite tie is possible. This gives
[product-weight](../src/Arithmetic/RamifiedProduct.agda) by Horner evaluation.
In (a + πX)Y, the weight of a is a multiple of b when finite. The finite
weight of πX has residue between 1 and b − 1 because X has at most b − 1
coefficients. Adding the weight of Y preserves that distinction when Y
is nonzero. The proof covers zero factors too.

## Interpolation

[OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, the display preceding eq:L-nodes](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9612-L9628)
uses nodes t(l) = π Σᵢ lᵢπⁱ, where lᵢ are the base-p digits of l.
Pair the digits of l and m from least significant to most significant,
padding with zeros. Each equal pair contributes one shift. The first
unequal pair contributes a nonzero difference of magnitude below p,
so adding a multiple of p cannot make it divisible by p.

[node-distance](../src/Arithmetic/RamifiedNodeDistance.agda) proves that
the weight of t(l) − t(m) is 1 + vₚ(l − m), including ∞ for equal inputs.
For p = 3 the numbers 7 and 4 have digits (1,2) and (1,1). The node
difference is π² and its weight is 2. The paper measures one unit as w/b.

### Digits of a natural number

[BaseDigits](../src/Arithmetic/BaseDigits.agda) lists the n lowest digits of
l by repeated division. `digits-value` recovers l when l < pⁿ. A larger n only
adds zero digits, and multiplying zero by π gives zero, so the node does not
depend on n (`node-digits`). Since l < pˡ, l digits always suffice. This
defines t(l) for every natural number, and
[natural-node-distance](../src/Arithmetic/RamifiedDigits.agda) states the
distance law for all l and m, with no bound to check.

The bound is needed in `digits-value`: with p = 3 and n = 1, the numbers 1 and
4 have the same digit list (1).

## The vectors form the ring ℤ[X]/(Xᵇ − p)

The vector (x₀, …, x_{b−1}) stands for x₀ + x₁X + … + x_{b−1}X^{b−1}. In the
quotient, Xᵇ = p, so multiplying by X moves each coefficient up one place and
returns the last one, times p, to the front. Horner's rule repeats this step.
For p = 3 and b = 2, (1 + 2X)(4 − X) = 4 + 7X − 2X² = −2 + 7X.

[BinomialQuotient](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/BinomialQuotient.agda) proves the
correspondence for Xᵇ − c over any commutative ring R:

1. Every step and every product agrees with the polynomial operation up to an
   explicit multiple of Xᵇ − c.
2. Xᵇ − c is monic, so division by it has a unique remainder of degree below b.
   Two vectors with congruent polynomials are therefore equal.
3. Folding the step over any coefficient list gives its remainder.

So the map from vectors to polynomials modulo Xᵇ − c is a ring isomorphism. It
is injective and respects both operations, so associativity, commutativity and
distributivity of the vector product follow from those of polynomials.
[RamifiedRing](../src/Arithmetic/RamifiedRing.agda) is the case R = ℤ, c = p.
Neither the ring laws nor the isomorphism uses that p is prime; the valuation
does.

The uniqueness of the remainder for a divisor with unit leading coefficient is
Theorem 1.1 of Chapter IV in S. Lang, *Algebra*, rev. 3rd ed., Springer, 2002.

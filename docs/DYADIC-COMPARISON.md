# Comparing finite dyadic tensors

[OpenAI, *Arithmetic tensor geometry*, Definition 5.1 and Lemma 5.2, pp. 12–13](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
compare tensors on the same ordered set of at least two points. Local dimensions can differ. The tensor on the right supplies copies. One family of local matrices must produce the whole approximation.

## Reading the test

For example, at copy exponent 2/3 and accuracy rate 4, every sufficiently large n needs m copies with m³ ≤ 2^(2n). At each coordinate the difference between Xⁿ and the image of those copies of Yⁿ must equal 2^(4n) times an integer plus a residual of absolute value at most 2^(−4n). Both errors can occur together. The matrices have height at most Kn for a single K across those levels.

[Definition51](../src/Arithmetic/DyadicComparison.agda) uses positive rational exponents a/b and the integer test mᵇ ≤ 2^(an). Taking a = 1 gives the reciprocal tests of `_⪯M_`. Conversely, the test for 1/b suffices for a/b. For a real exponent with a known positive rational lower bound the same argument applies. The real Archimedean step is external to Agda. Each request gives a slope and a threshold, so projecting the slopes constructs the budget function without choice.

The code uses `Ht h` for matrix entries. For a dyadic number the reduced denominator is a power of two, so it is at most 2ʰ exactly when scaling by 2ʰ gives an integer. Bounding that integer by 2^(2h) in absolute value is then equivalent to bounding the original magnitude by 2ʰ. This explains the encoding mathematically.

## Why padding costs no height

At each point use x+y coordinates. Place X in the first x and Y in the last y. For x = 1, y = 2 and two copies, a row (a,b,c,d) becomes (0,a,b,0,c,d), followed by two zero rows. The [executable example](../examples/haskell/DyadicPadding.hs) checks projection and height one with exact fractions. Run `runghc examples/haskell/DyadicPadding.hs`.

[Transport](../src/Arithmetic/DyadicPadding.agda) selects rows on the output side and columns on the supply side. Each new entry is zero or an old entry. The same holds for the error arrays under output selection. [Selectors](../src/Arithmetic/DyadicSelectorHeight.agda) retain these properties through powers and copies. Projection recovers a comparison with the same bounds even if a padded witness uses nonzero entries outside the occupied blocks.

## Adding a common summand

[Addition](../src/Arithmetic/DyadicComparisonAddition.agda) pads X and Y, applies `dsum-⪯M`, then projects while leaving the common summand unchanged. Finite dyadic entries give a common height H by `common-three`, hence the scaled numerator bound `Bounded H (H + H)`.

In each word of length n, the number j of supply factors determines the block. Large j permits the original comparison at a higher accuracy rate. For small j the formal proof uses a nonzero pivot and a rounded reciprocal in place of the paper’s primitive integral representative. Block diagonal maps share the largest copy count. For zero supply, `zero-target` forces zero demand.

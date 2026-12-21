# Arithmetic tensor geometry

Constructive Agda proofs about finite tensors, filtrations and integer lattices.

Tensor restriction asks which tensors can be obtained by a linear map at each leg.
Placing the legs in the plane assigns a cost to sharing a label. At two sites
the cost of a nonzero rational tensor is distance times log matrix rank
([Eto, Theorem 3.12](https://hexagonmath.org/pdf/2612.04265v1)).
This is where tensor geometry meets the library’s work on integer matrices.

Filtrations, Harder–Narasimhan theory and arithmetic descent form a parallel
development. The [roadmap](#roadmap) separates planar price laws, spectral existence
and arithmetic comparison.

All proofs are constructive and checked with `--safe --without-K`, with no postulates or holes.

- [Tutorial](docs/ATG-TEXTBOOK.md): definitions, motivation and examples, in order of dependency.
- [Theorem index](docs/THEOREM-INDEX.md): indexed results and assumptions, with links to the source.

## Roadmap

* [x] Finite mathematical foundations
  - [x] [Linear algebra and rank](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSubspace.agda)
  - [x] [Tensor products](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Tensor/Product.agda)
  - [x] [Subspace lattices](src/Presentation/Subspace.agda)
  - [x] [Relations](src/Relation/Difunctional.agda) and [duality](src/Presentation/SignedDuality.agda)
  - [x] [Homology and Künneth formulas over fields](src/Algebra/FieldKunneth.agda)
  - [x] [Finite distributive lattices and adapted bases](src/Presentation/AdaptedBasis.agda)
  - [x] [Recursive graded cancellation](src/Algebra/GradedRecursiveCancellation.agda) and [finite perturbation lemma](src/Algebra/Perturbation.agda)
  - [x] [Arrangement homology](src/Presentation/ValueHomology.agda) and [graded Künneth formula](src/Presentation/GradedKunnethDegrees.agda) over finite fields
  - [x] [Mapping cone exactness](src/Algebra/ConeTransfer.agda)
* [ ] Filtration geometry
  - [x] [Valued lattices](src/Lattice/Valued.agda)
  - [x] [Joint grades](src/Lattice/JointGrade.agda)
  - [x] [Harder–Narasimhan filtrations](src/HN/Series.agda)
  - [x] [Computable HN filtrations](src/HN/FiniteProducer.agda)
  - [x] [Dominance and uniqueness](src/HN/Uniqueness.agda)
  - [x] [Canonical strict HN chains](src/HN/FlagChain.agda) and [reduced grade profiles](src/HN/FlagProfile.agda)
  - [x] [Threshold maximizers](src/HN/Threshold.agda)
  - [x] [Jordan–Hölder length invariance](src/HN/JordanHolderPayoff.agda) for semistable integer payoffs
  - [x] [HN games: first-mover algorithm](src/HN/Game.agda), [duality](src/HN/GameDuality.agda) and [semistability](src/HN/GameRestrict.agda)
  - [x] [Stability](src/HN/StabilityFlags.agda) and [perturbation bounds](src/HN/PerturbationBound.agda)
  - [x] [Nested-lattice perturbations](src/HN/NestedPerturbation.agda) under supermodularity, with [sufficient conditions and counterexample](src/HN/NestedSupermodular.agda)
  - [x] [Rearrangement bounds](src/Lattice/RearrangementDistance.agda) for joint-grade tables and [Bruhat order of complete flags](src/Lattice/TableBruhat.agda)
  - [x] [Euclidean geometry on a common apartment](src/Filtration/Apartment.agda)
  - [ ] [Tensor-product filtration pairing](src/Lattice/TensorApartment.agda) — proved for split filtrations with additive grades
  - [ ] General filtration metric geometry beyond common apartments
  - [x] [Variational minimum and quadratic objective gap](src/HN/Variational.agda)
  - [x] [Semistability on constant-grade intervals of minimizers](src/HN/SemistableInterval.agda), starting on the HN polygon
  - [ ] Full variational characterization packaged as an equivalence with canonical HN flags
* [ ] Arithmetic geometry
  - [x] [Smith normal form](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/EuclideanSmith.agda)
  - [x] [Hermite normal form](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/Hermite.agda)
  - [x] [Valuations](https://github.com/verify-right/agda-number-theory/blob/develop/src/NumberTheory/Valuation.agda)
  - [x] [Graded determinant bounds](src/Arithmetic/DeterminantGrading.agda)
  - [x] [Majorization](src/Arithmetic/Majorization.agda)
  - [x] [Legendre criterion](src/Arithmetic/Legendre.agda), [decidable majorization](src/Arithmetic/MajorizationDecide.agda) and [Karamata equality](src/Arithmetic/KaramataEquality.agda)
  - [x] [Convex piecewise-linear functionals](src/Arithmetic/ConvexFunctional.agda)
  - [x] [Sorted tensor types](src/Arithmetic/TensorType.agda) — numerical profiles
  - [x] [Divisibility matching and diagonal tensor restriction](src/Arithmetic/DiagonalTensor.agda)
  - [x] [Smith determinant divisibility under products](src/Arithmetic/SmithProduct.agda) and [valuation bounds for powers](src/Arithmetic/SmithPowerValuation.agda)
  - [x] [Invariant-factor and p-adic profiles](src/Arithmetic/SmithPAdic.agda)
  - [x] [Symmetric-power determinant formula for 2×2 matrices over commutative rings](src/Arithmetic/SymmetricPowerDeterminantGeneral.agda)
  - [x] [Finite-prime adelic comparison at integer scale](src/Arithmetic/AdelicComparison.agda)
  - [x] [Uniqueness of invariant factors](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/SmithDivisors.agda)
  - [x] [Saturation](src/Arithmetic/Saturation.agda) and [arithmetic defects](src/Arithmetic/SaturationDefect.agda)
  - [x] [Saturation index](src/Arithmetic/SaturationIndex.agda) and [kernel correction](src/Arithmetic/MatrixCorrection.agda)
  - [x] [Cyclic Tor orders](src/Arithmetic/CyclicTor.agda) and [prime-power layer lengths](src/Arithmetic/TorLayer.agda)
  - [ ] [Integral Künneth formula](src/Arithmetic/KunnethLayer.agda) — numerical layer formula only
  - [ ] [Exact sequences](src/Arithmetic/ExactSequenceSandwich.agda) — numerical bounds from exactness certificates; general module-theoretic construction open
  - [ ] [Relative-position inequalities](src/Arithmetic/RelativePositionTriangle.agda) — type-level triangle from certificates; general DVR bridge open
* [ ] Arithmetic descent
  - [x] [Frobenius endomorphism](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Algebra/Frobenius.agda)
  - [x] [Semilinear maps](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Semilinear/Map.agda)
  - [x] [Artin–Schreier exactness](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ArtinSchreier.agda)
  - [x] [Truncated Witt vectors](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Polynomial/WittDwork.agda)
  - [ ] [Semilinear descent](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentCocycle.agda) — partial
  - [x] [Frobenius-stable subspace core](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusCore.agda) and [trace-dual reconstruction under exact order](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentExact.agda)
  - [x] [Weak admissibility and slope-zero semistability](src/HN/WeakAdmissibility.agda) in the finite lattice model
  - [x] [Tate twists of lattice degrees](src/HN/TateTwist.agda)
  - [x] [Truncated lattice pairs](src/Arithmetic/TruncatedLatticePair.agda) with common adapted basis
  - [x] [Truncated-series Smith length example](src/Presentation/LatticePairSeriesBridge.agda)
  - [x] [Affine fixed points and orbit drift on permutation cycles](src/Arithmetic/AffineOrbit.agda)
  - [x] [Shtuka defect composition with kernel correction](src/Arithmetic/ShtukaExact.agda) for standard integer lattices
  - [ ] Multiplicative Hilbert 90
  - [ ] General arithmetic shtukas
* [ ] Quantitative resource calculus
  - [x] [Quantitative adjunctions](src/HN/AdjunctionDefect.agda)
  - [x] [Rank-budget transport](src/HN/BudgetedMap.agda) and [meet/join adjunction defects](src/HN/MeetJoinAdjunction.agda)
  - [x] [Abstract defect composition and cocycle](src/Arithmetic/DefectCalculus.agda), with [nullity instance](src/Arithmetic/NullityDefect.agda)
  - [ ] Unified adjunction, saturation and matrix defect interface
  - [x] [Integer height bounds](src/Arithmetic/HeightCalculus.agda)
  - [x] [Resource composition](src/Algebra/ResourceComposition.agda)
  - [x] [Compositional resource certificates](src/Algebra/CertifiedChain.agda)
  - [x] [Composition of invariant-preserving stages](src/Algebra/CertifiedStage.agda) with attached resource profiles
  - [x] [Recursive cost certificates](src/Algebra/RecursiveCost.agda)
  - [x] [Strassen base-step correctness](src/Algebra/StrassenCorrect.agda), [operation counts and growth bounds](src/Algebra/StrassenCost.agda)
  - [ ] End-to-end recursive implementation with machine-checked resource accounting
  - [ ] Certified bit complexity
  - [ ] General algorithmic complexity

### Planar tensor geometry

**Active route.** Start with a price on rational tensors and derive what
the planar axioms force. [Eto, *The Integers We Thought We Knew*](https://hexagonmath.org/pdf/2612.04265v1)
gives a shorter proof of the shared-label formula and a direct proof of
joint convexity. Both start with a supplied price. Constructing such prices
and understanding the geometry of the whole spectrum remain goals of the
[longer route](#general-spectral-geometry).

The lists below track mathematical objectives. The [theorem index](docs/THEOREM-INDEX.md#planar-tensor-geometry-finite-route-lemmas-eto)
records individual proofs and their assumptions.

### Direct planar proofs

* [x] **Shared finite tools.** [Select levels by rational interpolation](src/Arithmetic/RationalLevel.agda), [extract a degeneration on powers](src/Arithmetic/RationalBini.agda) and [remove linear label overhead](src/Arithmetic/LinearOverhead.agda) under explicit grouping and Archimedean order assumptions.
* [ ] **Recover geometry from wires** (A.1–A.4). Derive label prices from the preflat laws and transport them across regrouping, renaming and insertion of trivial legs.
  - [x] [Copy a label](src/Arithmetic/CopyPrice.agda) under explicit price and order assumptions and deduce [intersecting submodularity](src/Arithmetic/Intersecting.agda).
  - [x] [Bound paths and prove hull invariance](src/Arithmetic/PathHull.agda) given endpoint and segment certificates.
  - [x] [Construct the certificates from convex combinations](src/Arithmetic/ConvexSites.agda), with [the convex split](src/Arithmetic/ConvexSplit.agda) and [certificate witnesses](src/Arithmetic/ConvexCertificate.agda).
  - [x] [Extend a shape and its map families by singleton legs](src/Arithmetic/UnitPrefix.agda), [lifting identity actions and restriction](src/Arithmetic/UnitMapPrefix.agda), at [a fresh-site prefix](src/Arithmetic/MaskPrefix.agda) on the index set.
  - [x] [Realize a shared label on a mask](src/Arithmetic/UnitLabelPrefix.agda) and [push its tensor along an injection to transport it across an inactive prefix](src/Arithmetic/TensorPrefixPush.agda), [identify the pushforward placement with the extension](src/Arithmetic/PlacementPrefix.agda), [transport the hull price along it](src/Arithmetic/HullPrefix.agda) and [forget inactive auxiliary sites while keeping the weighted point](src/Arithmetic/HullForget.agda).
  - [x] [Move the distinguished fresh site past the other auxiliary sites](src/Arithmetic/ExchangePrefix.agda) via an explicit permutation, with mask transport and the pointwise tensor reindexing law.
* [ ] **Identify the shared-label price with half the hull perimeter times log alphabet size** (Theorem 3.4). This requires only a preflat.
  - [x] [Prove the triangle bound using progression-free sets](src/Arithmetic/TrianglePrice.agda) (A.5), via a [paraboloid bound](src/Arithmetic/Paraboloid.agda), [triangle sizes](src/Arithmetic/TriangleSizes.agda), [site selection](src/Arithmetic/TriangleSelection.agda) and [packing](src/Arithmetic/TrianglePacking.agda).
  - [x] [Establish the cut width identity](src/Arithmetic/CutMasks.agda) for lines, triangles and cuts (A.6).
  - [ ] Split a noncollinear hull into smaller pieces. Show that the excess of mean width over normalized price is nonnegative (A.7–A.9). [Blending an affine form between bounds](src/Arithmetic/ProjectionBlend.agda), [locating the zero-crossing of a cut](src/Arithmetic/CutIntersection.agda) and [bounding an open side plus two extremes by the hull size](src/Arithmetic/CutCounts.agda) (Lemma A.9) are available but not yet connected.
  - [ ] Add two distant points, cut back along supporting lines and drive the excess to zero (A.10).
* [ ] **Characterize spectral points at positive width** (Theorem 3.5).
  - [x] [Extract one synchronized copy per word of fixed weight](src/Arithmetic/GroupedWordProjection.agda) from a power of a direct sum.
  - [x] [Identify the degree-k group of word masses with the k-th binomial term](src/Arithmetic/WordMass.agda) of the weighted sum, and [bound the weighted sum by the largest group](src/Arithmetic/LargestGroup.agda).
  - [x] [Reassemble the padded fixed-degree groups back to one leg's direct-sum power](src/Arithmetic/WordReassembly.agda), the converse of GroupedWordProjection, for a single leg on each side.
  - [x] [State a generic normalized-price interface](src/Arithmetic/NormalizedPrice.agda) (restriction monotonicity plus copy, product and power laws) and [lift restriction comparison to it](src/Arithmetic/NormalizedRestriction.agda); [eliminate polynomial overhead constructively](src/Arithmetic/PolynomialFactor.agda) and [compare powers without logarithms or limits](src/Arithmetic/PowerComparison.agda) to prove [the finite lower comparison](src/Arithmetic/WordPriceLower.agda) (x+y)ⁿ ≤ (n+1)R(T⊕U)ⁿ.
  - [ ] Prove the finite upper comparison. This needs a subadditivity (step) law for the normalized price under tensor direct sum, plus a decidable-zero test on tensors, neither of which exists yet; no merged lemma supplies it.
  - [ ] Transfer preflat monotonicity to degeneration, catalytic restriction and asymptotic restriction.
  - [ ] Prove that the sum law is equivalent to additivity of the normalized value on direct sums.
* [ ] **Prove joint convexity and translation invariance for flats** (Theorem A.11).
  - [x] [Price the two adjacent exterior degrees](src/Arithmetic/CornerRoute.agda) from the [fermionic split](src/Arithmetic/FermionSplit.agda) with uniform error, [iterated to interior degrees](src/Arithmetic/CornerIteration.agda), [priced](src/Arithmetic/DegreePrice.agda) and [induced on moving legs](src/Arithmetic/MovingLegs.agda).
  - [x] [Derive midpoint convexity](src/Arithmetic/DiscreteChord.agda) and [rational convexity with translation invariance](src/Arithmetic/PricedDegree.agda) under explicit assumptions, replacing exponential degree selection with direct price comparisons.
  - [x] [Construct rational chords between arbitrary placements without dividing prices](src/Arithmetic/PlanarChord.agda) and derive [rational convexity from midpoint convexity without continuity](src/Arithmetic/PlacementMotion.agda) (A.11(b)) and [translation invariance from local motion bounds and joint midpoint convexity](src/Arithmetic/PlanarTranslation.agda) (A.11(c)). The remaining challenge is A.11(a) for concrete tensor prices; these proofs state exactly the assumptions it must supply.
* [ ] **Determine the square value for every preflat** (Theorems 7.7–7.8).
  - [x] [Supply the synchronized source](src/Arithmetic/SquareWireSupply.agda), [identify the leading coefficient of the filtered sum](src/Arithmetic/SquareLeadingTerm.agda) and [bound the local ε-exponent degree](src/Arithmetic/SquareLocalDegree.agda).
  - [x] [Factor the identity delta on the paired alphabet](src/Arithmetic/SquareWireDelta.agda) into two opposite identity wires, and [supply the Vandermonde node and weight data](src/Arithmetic/SquareNodeWeights.agda) the filter needs.
  - [x] [Show matching entries of the two vertex maps on one diagonal multiply to a single monomial](src/Arithmetic/SquareMonomials.agda), reused for the other diagonal.
  - [ ] Match the star upper bound by a five-site degeneration for rational matrices with every entry nonzero. Connect the polynomial action to the filtered sum and apply [interpolation](src/Arithmetic/RationalBini.agda).
  - [ ] Apply the construction to powers and eliminate the constant loss to obtain 4 log q. This branch is independent of the mean-width law.

### Arithmetic comparison

* [ ] **Two sites** (Eto, Theorem 3.12 and Proposition 5.5). Identify price with distance times log rank and prove both the one-prime and simultaneous finite-prime estimates.
  - [x] [Compress integral matrices and combine prime budgets on powers](src/Arithmetic/SmithComparison.agda).
  - [x] [Prove monotonicity and scaling of the prime budget](src/Arithmetic/BudgetOrder.agda) under pointwise exponent bounds, and [the uniform-deficit bound](src/Arithmetic/UniformDeficit.agda) it combines with to give [the two-site budget comparison](src/Arithmetic/BudgetDeficit.agda), with [the leading rank factor dropped from the power comparison](src/Arithmetic/EnergyPowerBudget.agda), [squared and reflected to cancel the common exponent](src/Arithmetic/RankLossBudget.agda) using [the linear growth gap between consecutive powers](src/Arithmetic/GeometricRankGap.agda).
  - [ ] Convert a uniform price gap to relative rank decay and obtain the norm bound. A two-site result does not imply comparison at all placements.
* [ ] **Arithmetic preorders** (Eto, Theorem 4.3). Convert between the two arithmetic witnesses on integral tensors using sign expansions, height bounds and interpolation. Keep ordinary versus modular asymptotic restriction open.
* [ ] **Arithmetic input for a single functional** (Eto, §§5–6). Track the hypotheses needed to pass from [finite CRT bounds](src/Arithmetic/CRTPriceBound.agda) to global comparison. Test which implications survive for a fixed functional.

### General spectral geometry

**Longer route, retained for later study.** The two OpenAI papers address
existence, curvature and arithmetic transfer. The direct planar proofs
above can replace parts of the argument once the required price laws are
available. They leave these stronger objectives open.

* [ ] [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
  - [ ] Flattening rank as a spectral point (§2)
    - [x] [Local restriction witnesses](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Restriction.agda) and [transport of cut factorizations](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/CutRank.agda) by `factor-mono`
    - [ ] For a fixed nontrivial cut over a finite field, prove that a factorization through r coordinates exists exactly when the flattened matrix has rank at most r. Extend the indexing used in [CrossingRank](src/Arithmetic/CrossingRank.agda) to arbitrary shapes.
    - [ ] Relate [partywise products and direct sums](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Legwise.agda) to Kronecker products and block diagonals. Reindex product coordinates and remove the zero rows and columns from mixed summand choices. Apply `Tensor.CutSpectrum.rank-diag` and `KroneckerRank.kronecker-rank`.
    - [ ] Prove strict comparison over **all** spectral points and transfer of joint spectral values across field extensions (Lemmas 2.2–2.3). A fixed cut gives necessary tests for restriction.
  - [ ] Integral crossing decompositions (§§3–4)
    - [x] [Two transverse cuts and their ordinary sum](src/Arithmetic/Crossing.agda) with [finite-field rank bounds](src/Arithmetic/CrossingRank.agda) on the respective cuts
    - [x] [Exterior bases](src/Arithmetic/FermionBasis.agda), [creation and annihilation identities](src/Arithmetic/FermionOperators.agda) and [factorization through adjacent grades](src/Arithmetic/FermionCrossing.agda) (3.2)
    - [x] [Assembly of channels indexed by blocks and multiplier terms](src/Arithmetic/FermionChannels.agda)
    - [ ] Expand normal products by partial matchings. Prove the pole and residual weight identity needed by `FermionPoleBudget`, then identify the signed sum over full matchings with the determinant in (4.1).
    - [ ] Use `FermionLabel.basis↔increasing` to reindex the sum in `FermionPascal.inverse`. Combine the fixed-degree inverses into one left inverse on nonempty energy-bounded labels.
    - [ ] Prove the energy shift of each field coefficient. Apply `FermionShiftBounds` to restrict the two intermediate sums, assemble the channels and remove the pairing with `CrossingInverse`.
    - [ ] Transport the integral identity to each field using [preservation of finite sums under coefficient maps](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Naturality.agda). Derive the shifted rank exponents separately from state-count asymptotics (Theorem 4.1).
  - [ ] Geometry of spectral prices (§§2–6)
    - [x] [Conditional bounds for natural-number charges](src/Arithmetic/TensorCharge.agda) and [finite kernel composition](src/Arithmetic/CrossingCharge.agda)
    - [ ] Prove that wire contraction is a local restriction. Use product prices and binary wire normalization to derive the triangle inequality.
    - [ ] Derive geodesic extension and joint convexity of placement. Combine these with shifted crossing and norm rigidity to prove the squared midpoint inequality and CAT(0) curvature for complete geodesic spectral spaces (Theorem 4.3).
    - [ ] Instantiate the [intersecting-set argument](src/Arithmetic/Intersecting.agda) with spectral copying (Proposition 5.2). Use progression-free sets to restrict three triangle wires to a large diagonal.
    - [ ] Lift the [finite projected triangle identity](src/Arithmetic/ProjectionWidth.agda) to real directions. Combine normalized averaging, convex-hull invariance and approximation by triangle support functions to obtain mean width on spectral flats (Theorem 5.3).
    - [ ] Combine the shifted upper bound with a lower bound from a spectral plane supplied by Theorem 1.2 to obtain the sharp common crossing exponent (Corollary 6.2).
  - [ ] Existence of spectral flats and Euclidean prices (§§7–16)
    - [ ] Extend [exact substitution under contraction](src/Arithmetic/WireRewrite.agda) to a bound on approximation gaps (Lemma 8.2). Under a maximal flat dimension, derive routing and approximation of tagged permutations.
    - [ ] Convert a squared-distance inequality valid at every spectral point into a wire expansion for a fixed motif (Theorem 12.1). Combine [selector consistency](src/Arithmetic/ConnectedSelector.agda), [diagonal summation](src/Arithmetic/SelectorCount.agda), [width grouping](src/Arithmetic/WidthBuckets.agda) and [payload splitting](src/Arithmetic/PayloadSplit.agda) to realize the resulting branch sum on a connected supply graph.
    - [ ] Combine port graphs and the six-party energy saving with motif conversion to prove iterated network compression (§13).
    - [ ] Combine descent, grid reuse and simulation to rule out a maximal flat dimension over finite fields (§§14–16).
    - [ ] Transfer flat existence to every field and construct isometry-invariant prices on real Hilbert spaces (Theorems 1.2, 6.1 and 1.1).

### Modular spectral geometry and arithmetic transfer

The second OpenAI paper develops the modular analogue, including
two-error approximation and existence of modular flats. Its single-cut
bounds share determinant methods with [two-site comparison](#arithmetic-comparison).

* [ ] [Arithmetic tensor geometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
  - [ ] Rank across one cut under a norm error and a divisible error (§2)
    - [x] [Integer matrix decompositions and decidable relative error tests](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda), with [squared Frobenius norms of Kronecker products and powers](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda)
    - [x] [Lower bound on residual energy](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/Retention.agda) given a scaled kernel projector satisfying the diagonal and trace equations
    - [ ] Decompose the flattening of a product of shared labels into disjoint identity blocks after removing zero rows and columns. Select a block with small relative error and construct its kernel projector.
    - [ ] Use a nonzero minor from [rational determinantal rank](src/Arithmetic/RationalRank.agda). Bound its absolute value below by divisibility and above by the Frobenius norm to obtain Theorem 2.1.
  - [ ] From ordinary to modular spectral points (§§3–5)
    - [ ] Reuse ordinary spectral comparison, scalar extension and the curvature argument from [spectral geometry](#general-spectral-geometry). Extend the shared-label formula from whole Euclidean flats to convex regions (Theorem 4.2).
    - [ ] Prove that dyadic approximation defines a semiring preorder. Track denominator loss and growth of the small error under local maps using [integer height bounds](src/Arithmetic/HeightCalculus.agda).
    - [ ] Characterize this preorder by weak inequalities at every modular spectral point (Lemma 5.3). Show that comparison in any even radix implies binary comparison.
    - [ ] Preserve modular monotonicity when inserting points on segments and passing to a complete geodesic extension. Derive a uniform cube obstruction if the next flat dimension is missing.
  - [ ] Two-error bounds and existence of modular flats (§§6–15)
    - [ ] Assuming a modular k-flat, pass from high-precision approximations to modular comparison. Use boundary flux and wire tests to bound the cost of approximating shared labels (Theorems 6.1 and 8.1).
    - [ ] Derive the correlation bound by averaging signs and permutations of shared labels (Theorem 8.3).
    - [ ] Extend [exact wire substitution](src/Arithmetic/WireRewrite.agda) to dyadic templates. Group small corrections before expanding divisible terms, whose magnitudes can be arbitrarily large (Corollary 5.11 and Lemma 9.2).
    - [ ] Under cube exclusion, combine compression, tagged routing and descent to contradict the lower bound in the current dimension. Conclude that modular flats exist in every finite dimension (Theorem 5.8).
    - [ ] Extend the modular plane’s ordinary rational evaluations to complex tensors. Combine the flat diagonal law and the two-error bound to obtain Theorem 1.1 and its per-copy consequence.
  - [ ] Arithmetic transfer and circuit bounds (§§16–17)
    - [ ] Derive the single-cut transfer bounds from Theorem 2.1 using trace integrality, rounding and place constraints (Theorem 16.5 and Corollary 16.8).
    - [ ] Prove the number-field covering estimate and archimedean transfer. For finite-prime transfer, supplement [exact interpolation](src/Arithmetic/VandermondeInverse.agda) with coefficient bounds on sets of positive measure (Theorems 16.4 and 16.7).
    - [ ] Construct polynomial certificates for two-phase circuits under the controller, follower and approximation hypotheses of Lemma 17.1.
  - [ ] Gaussian cut formula for abelian codes (Appendix A)
    - [x] [Subgroup cut rank over finite fields](src/Group/SubgroupRank.agda) and [factorization of successive observation counts](src/Group/SuccessiveObservationsChain.agda)
    - [ ] Construct digits readable from individual symbols and a decoder for feasible prefixes. Use [summation by parts](src/Finite/Abel.agda) to relate projection order to cut weights, then prove the Gaussian formula by extrusion and averaging.
  - [ ] Scored exterior powers (Appendix B)
    - [ ] Use the [fixed-degree subset basis](src/Arithmetic/FermionBasis.agda) to group determinant columns by color. Track the permutation sign when splitting a sector into two blocks and prove the finite-length estimate.
    - [ ] Prove span invariance at equal position and score, then submodularity for lists whose common inputs span the ambient space. Lift the scalar support formula to the expected maximum over column bases (Theorem B.1).

### Applications

- [x] [Finite lattice examples](src/Lattice/ValuedExample.agda)
- [x] [Code geometry](src/Group/CodeCut.agda)
- [x] [Constructive border-rank lower bound from flattenings](src/Tensor/BorderFlattening.agda)
- [ ] [Quantum error correction](src/QEC/ProductDistance.agda) — product-distance bounds and [CSS cleaning](src/QEC/CSSCleaning.agda); general theory incomplete
- [ ] General arithmetic-geometric applications

### Related research with different hypotheses

- [Common apartments](src/Filtration/Apartment.agda) give explicit weighted Euclidean coordinates for filtrations. The spectral curvature proof must work without assuming Euclidean coordinates.
- [Lattice submodularity](src/Lattice/Submodular.agda) uses a modular valuation. Shared-label prices require a copying inequality on site sets.
- [Integer diagonal restriction](src/Arithmetic/DiagonalCriterion.agda) classifies two-sided matrix maps by divisibility. Multipartite restriction requires a separate linear map at each party.
- [Resource composition](src/Algebra/ResourceComposition.agda) supplies additive work budgets for `TensorCharge.pipeline`. Its error recurrence does not establish a spectral approximation gap.

## Scripts

- [gen-m3-example.py](scripts/gen-m3-example.py) - generates lattice examples
- [gen-hn-m3-examples.py](scripts/gen-hn-m3-examples.py) - generates HN examples
- [multiplicity_dims.py](scripts/multiplicity_dims.py) - computes multiplicity-code dimensions

## Dependencies

```sh
find src -name '*.agda' -exec agda {} \;
```

Finite tensor algebra, linear algebra and Smith normal forms
live in [agda-linear-algebra](https://github.com/verify-right/agda-linear-algebra).

Here we develop their geometric and arithmetic applications.

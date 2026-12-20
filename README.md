# Arithmetic tensor geometry

Constructive Agda proofs about finite tensors, filtrations and integer lattices.

The project studies an object together with a filtration, such as a tensor with its flattening ranks across cuts, or a lattice with its subobjects. Each piece has a size: a rank, a degree or a valuation. The library proves comparison laws for these sizes:

- Harder–Narasimhan filtrations: existence, uniqueness and stability under perturbation;
- invariant factors and majorization inequalities for integer matrices;
- resource bounds that compose, such as height and cost certificates.

All proofs are constructive and checked with `--safe --without-K`, with no postulates or holes.

- [Tutorial](docs/ATG-TEXTBOOK.md): definitions, motivation and examples, in order of dependency.
- [Theorem index](docs/THEOREM-INDEX.md): every module and what it proves, with links to the source.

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
* [ ] Applications
  - [x] [Finite lattice examples](src/Lattice/ValuedExample.agda)
  - [x] [Code geometry](src/Group/CodeCut.agda)
  - [x] [Constructive border-rank lower bound from flattenings](src/Tensor/BorderFlattening.agda)
  - [ ] [Quantum error correction](src/QEC/ProductDistance.agda) — product-distance bounds and [CSS cleaning](src/QEC/CSSCleaning.agda); general theory incomplete
  - [ ] General arithmetic-geometric applications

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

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
* [ ] Filtration geometry
  - [x] [Valued lattices](src/Lattice/Valued.agda)
  - [x] [Joint grades](src/Lattice/JointGrade.agda)
  - [x] [Harder–Narasimhan filtrations](src/HN/Series.agda)
  - [x] [Computable HN filtrations](src/HN/FiniteProducer.agda)
  - [x] [Dominance and uniqueness](src/HN/Uniqueness.agda)
  - [x] [Stability](src/HN/StabilityFlags.agda) and [perturbation bounds](src/HN/PerturbationBound.agda)
  - [ ] [Full variational characterization](src/HN/Variational.agda) — partial
* [ ] Arithmetic geometry
  - [x] [Smith normal form](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/EuclideanSmith.agda)
  - [x] [Hermite normal form](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/Hermite.agda)
  - [x] [Valuations](https://github.com/verify-right/agda-number-theory/blob/develop/src/NumberTheory/Valuation.agda)
  - [x] [Graded determinant bounds](src/Arithmetic/DeterminantGrading.agda)
  - [x] [Majorization](src/Arithmetic/Majorization.agda)
  - [x] [Uniqueness of invariant factors](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/SmithDivisors.agda)
  - [x] [Saturation](src/Arithmetic/Saturation.agda) and [arithmetic defects](src/Arithmetic/SaturationDefect.agda)
  - [ ] [Exact sequences](src/Arithmetic/ExactSequenceSandwich.agda) — partial
  - [ ] [Relative-position inequalities](src/Arithmetic/RelativePositionTriangle.agda) — partial
* [ ] Arithmetic descent
  - [x] [Frobenius endomorphism](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Algebra/Frobenius.agda)
  - [x] [Semilinear maps](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Semilinear/Map.agda)
  - [x] [Artin–Schreier exactness](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ArtinSchreier.agda)
  - [x] [Truncated Witt vectors](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Polynomial/WittDwork.agda)
  - [ ] [Semilinear descent](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentCocycle.agda) — partial
  - [ ] Multiplicative Hilbert 90
  - [ ] General arithmetic shtukas
* [ ] Quantitative resource calculus
  - [x] [Quantitative adjunctions](src/HN/AdjunctionDefect.agda)
  - [x] [Integer height bounds](src/Arithmetic/HeightCalculus.agda)
  - [x] [Resource composition](src/Algebra/ResourceComposition.agda)
  - [x] [Compositional resource certificates](src/Algebra/CertifiedChain.agda)
  - [x] [Recursive cost certificates](src/Algebra/RecursiveCost.agda)
  - [ ] Certified bit complexity
  - [ ] General algorithmic complexity
* [ ] Applications
  - [x] [Finite lattice examples](src/Lattice/ValuedExample.agda)
  - [x] [Code geometry](src/Group/CodeCut.agda)
  - [ ] [Quantum error correction](src/QEC/ProductDistance.agda) — partial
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

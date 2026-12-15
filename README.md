# agda-tensor-geometry

Constructive finite fragment of arithmetic tensor geometry: placed tensors,
code-cut geometry, arithmetic realizations and their comparison laws.

## Dependency boundary

The modules import 41 modules of `agda-linear-algebra` (finite tensors, rank certificates, matrices, determinants, elimination),
12 of `agda-math` (`Integer.Smith`, `Integer.Hermite`, `Matrix.Determinant.Triangular`, `NumberTheory.Valuation`, and their
imports) and 8 of `agda-probability` (counting). The exact revisions of the last full check are in `docs/REPRODUCING.md`.

`agda-math` must not contain modules that `agda-linear-algebra` also provides: two libraries with the same module name cannot be
combined. The branch `atg-dependencies` of `agda-math` adds the three modules this repository needs
(`Matrix.Determinant.Triangular`, `Matrix.Determinant.Block`, `NumberTheory.Valuation`) to `develop` and removes the duplicate
`Ring.IntegerSolver`.

Finite tensor algebra, restriction and flattening rank live in `agda-linear-algebra`
(`Tensor.*`). This repository holds what needs group or arithmetic structure on top.

## Licence

Apache-2.0 (`LICENSE`). `NOTICE` records the provenance of the mathematics and the licences of the cited sources.

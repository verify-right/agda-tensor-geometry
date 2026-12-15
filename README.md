# agda-tensor-geometry

Constructive finite fragment of arithmetic tensor geometry: placed tensors,
code-cut geometry, arithmetic realizations and their comparison laws.

## Dependency boundary

Depends on `agda-linear-algebra` (finite tensors, rank certificates, Kronecker laws),
`agda-math` (Smith and Hermite normal forms, group and Fourier developments),
`agda-finite-fourier`, `agda-probability` and `agda-number-theory`.

`agda-math` must be taken at a revision without the modules extracted into
`agda-linear-algebra`. Its `develop` branch (406722d) has none of them except an
identical `Ring.IntegerSolver`; its `minor-inverse` branch still has 33 duplicates
and cannot be combined. A combined check of `Integer.Smith` with `Tensor.Finite`
passes at `develop` 406722d with `agda-linear-algebra` `atg-finite-tensor`.

Finite tensor algebra, restriction and flattening rank live in `agda-linear-algebra`
(`Tensor.*`). This repository holds what needs group or arithmetic structure on top.

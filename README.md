# agda-tensor-geometry

Constructive finite fragment of arithmetic tensor geometry: placed tensors,
code-cut geometry, arithmetic realizations and their comparison laws.

## Dependency boundary

Depends on `agda-linear-algebra` (finite tensors, rank certificates, Kronecker laws),
`agda-finite-fourier` (finite abelian group enumerations), `agda-probability` and
`agda-number-theory`. It does **not** depend on `agda-math`, which still contains
copies of the modules now in `agda-linear-algebra` (same module names). Results that
need `agda-math` (`Integer.Smith`, `Integer.Hermite`) wait for their migration.

Finite tensor algebra, restriction and flattening rank live in `agda-linear-algebra`
(`Tensor.*`). This repository holds what needs group or arithmetic structure on top.

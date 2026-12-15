# Reproducing the build

Licence: Apache-2.0 (`LICENSE`); provenance of the mathematics in `NOTICE`.

## Toolchain

- Agda 2.9.0 (`agda --version`). All modules use `--safe --without-K`.
- agda-stdlib v2.4.1 (`ac7c79b24`).

## Dependency revisions

| Library | Revision | Branch | Provides |
|---|---|---|---|
| agda-linear-algebra | `7689110` | `atg-finite-tensor` | Finite tensors, rank, matrices, determinants, elimination. |
| agda-math | `37eca95` | `atg-dependencies` | `Integer.Smith`, `Integer.Hermite`, `Matrix.Determinant.Triangular`, `NumberTheory.Valuation`. Branched from `origin/develop` (`406722d`). |
| agda-probability | `b8da29e` | | `Counting`. |
| agda-polynomial-algebra | `fe8875a` | | Declared in `agda-math.agda-lib`; no module is imported. |

agda-math must not contain modules that agda-linear-algebra provides (two libraries with the same module name cannot be combined); `atg-dependencies` removes the duplicate `Ring.IntegerSolver`.

The library file lists the `.agda-lib` files of the standard library, agda-probability, agda-polynomial-algebra, agda-linear-algebra, agda-math and this repository, one per line.

## Check

```
scripts/check-all.sh LIBRARY_FILE [agda] [LOG]
```

`LIBRARY_FILE` has one `.agda-lib` path per line. The script checks each module separately with `-M8G` and a 300 s limit and writes the version, revision and per-module times to `LOG`. The check is deterministic; the slowest modules are `Arithmetic.SmithValuation` and `Arithmetic.SmithBudget` (about 7 s each, 1 GB).

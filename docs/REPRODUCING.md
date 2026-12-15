# Reproducing the build

## Toolchain

- Agda 2.9.0 (`agda --version`). All modules use `--safe --without-K`.
- agda-stdlib v2.4.1 (`ac7c79b24`).

## Dependency revisions

The library file lists, in order: the standard library and the `.agda-lib` files of the dependencies below. The last full check used these exact trees.

| Library | Revision | Notes |
|---|---|---|
| agda-linear-algebra | `77d08d7` (branch `atg-finite-tensor`) | |
| agda-math | `56a883d` (branch `depend-on-linear-algebra`) | Provides `Integer.Smith`, `Matrix.Determinant`, `NumberTheory.Valuation`. |
| agda-probability | `b8da29e` | Provides `Counting`. |
| agda-polynomial-algebra | `fe8875a` (branch `smallwood-plus`) | |
| agda-finite-fourier | `478c721` (branch `consolidate-quadratic-crt`) | |
| agda-number-theory | `616ead0` (branch `modular-arithmetic`) | |

The checked trees were exported copies of these revisions, so uncommitted changes in the development checkouts did not affect the check. Only agda-linear-algebra was used directly from its checkout (clean at `77d08d7`).

## Check

```
scripts/check-all.sh LIBRARY_FILE [agda] [LOG]
```

`LIBRARY_FILE` has one `.agda-lib` path per line. The script checks each module separately with `-M8G` and a 300 s limit and writes the version, revision and per-module times to `LOG`. The check is deterministic; the slowest modules are `Arithmetic.SmithValuation` and `Arithmetic.SmithBudget` (about 7 s each, 1 GB).

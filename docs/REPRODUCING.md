# Reproducing the build

## Toolchain

- Agda 2.9.0 (`agda --version`). All modules use `--safe --without-K`.
- agda-stdlib v2.4.1 (`ac7c79b24`).

## Dependency revisions

The library file lists, in order: the standard library and the `.agda-lib` files of the dependencies below. The last full check used these exact trees.

| Library | Revision | Notes |
|---|---|---|
| agda-linear-algebra | `9803f47` (branch `atg-migration`) | Used directly from its checkout. |
| agda-math | not registered | The last full check (155 modules) ran without it (158 modules at b0ebc7f). |
| agda-probability | `b8da29e` | Provides `Counting`. |
| agda-polynomial-algebra | `80f767e` (branch `multivariate-witt`) | Used directly from its checkout. |
| agda-finite-fourier | `478c721` (branch `consolidate-quadratic-crt`) | |
| agda-number-theory | `d5c3dd2` (branch `atg-migration`) | Used directly from its checkout. |

The checked trees were exported copies of these revisions, so uncommitted changes in the development checkouts did not affect the check. agda-linear-algebra, agda-polynomial-algebra and agda-number-theory were used directly from their checkouts at the revisions above. agda-probability and agda-finite-fourier were exported copies; the agda-probability export is the `Matrix.*` layer at `b8da29e`.

## Check

```
scripts/check-all.sh LIBRARY_FILE [agda] [LOG]
```

`LIBRARY_FILE` has one `.agda-lib` path per line. The script checks each module separately with `-M8G` and a 300 s limit and writes the version, revision and per-module times to `LOG`. The check is deterministic; the slowest modules are `Arithmetic.SmithValuation` and `Arithmetic.SmithBudget` (about 7 s each, 1 GB).

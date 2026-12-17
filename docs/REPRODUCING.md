# Reproducing the build

## Toolchain

- Agda 2.9.0 (`agda --version`). All modules use `--safe --without-K`.
- agda-stdlib v2.4.1 (`ac7c79b24`).

## Dependency revisions

The library file lists, in order: the standard library and the `.agda-lib` files of the dependencies below. The last full check used these exact trees.

| Library | Revision | Notes |
|---|---|---|
| agda-linear-algebra | `b8227a1` (branch `atg-migration`) | Used directly from its checkout. |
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

## Individual dependency checks

The modules below were individually checked through agda-linear-algebra `6ff495c` using Agda 2.9.0, stdlib `ac7c79b24` and an agda-probability source export at `b8da29e`. The table above records the full ATG check.

From the agda-linear-algebra checkout, set `ATG_STDLIB_SRC` and `ATG_PROBABILITY_SRC` to the pinned source directories.

```sh
for module in Freyd/RowIntersection LinearAlgebra/RankSubspace Freyd/RowIntersectionF2 LinearAlgebra/ThreeLinesF2 Freyd/IntegerExample \
  LinearAlgebra/ConditionalInformationF2 LinearAlgebra/ConditionalIndependence LinearAlgebra/BivariantRankF2 Freyd/Homology LinearAlgebra/LogicalSupport
do
  timeout 300 agda --no-libraries --safe --without-K \
    -i "$ATG_STDLIB_SRC" -i "$ATG_PROBABILITY_SRC" -i src \
    "src/$module.agda" +RTS -M8G -RTS || exit
done
```

The separate CSS consumer check used agda-qec `f19f4b8` and agda-coding-theory `e670509` with the same Agda, stdlib and probability revisions. Add the source paths for those libraries and the pinned polynomial, finite Fourier and number-theory libraries, then type-check `Coding/Vector/Examples/LogicalSupport.agda` in agda-qec with the same flags and limits.

## Individual group and modular arithmetic checks

At `e707d66`, the following modules had passed individual checks since the last aggregate. Use the same stdlib and probability exports as above, agda-linear-algebra `6ff495c` and agda-number-theory `d5c3dd27a2bfdd1c96dfde55f1f7d1925d45b953`. Run from agda-tensor-geometry with sibling checkouts.

```sh
for module in Group/SuccessiveObservationsExample Arithmetic/ModularFibre Arithmetic/PrimePowerImageExample Arithmetic/SmithImageExample
do
  timeout 300 agda --no-libraries --safe --without-K \
    -i "$ATG_STDLIB_SRC" -i "$ATG_PROBABILITY_SRC" -i ../agda-linear-algebra/src \
    -i ../agda-number-theory/src -i src "src/$module.agda" +RTS -M8G -RTS || exit
done
```

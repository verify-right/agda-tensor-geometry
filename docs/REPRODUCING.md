# Reproducing the build

## Toolchain

- Agda 2.9.0 (`agda --version`). All modules use `--safe --without-K`.
- agda-stdlib v2.4.1 (`ac7c79b24`).

## Dependency revisions

All 188 Agda modules under `src` passed at `d3cd429d6095f628763f1ea726f467668e201e43`. The library file contained one absolute path to each `.agda-lib` file, in the order below.

| Library | Revision | Source |
|---|---|---|
| standard-library | `ac7c79b24ecf16cf82decc872d2690c2ee9d8498` | Export |
| agda-probability | `b8da29e880bbe06b96ec59a7765cd849fb5ab0c5` | Full source export |
| agda-linear-algebra | `6ff495c9625bb80e968d7ec6c11096f75a46bae1` | Checkout |
| agda-polynomial-algebra | `80f767e23472c05b369c5a2efcf20d2dea70a25b` | Checkout |
| agda-number-theory | `d5c3dd27a2bfdd1c96dfde55f1f7d1925d45b953` | Checkout |
| agda-finite-fourier | `478c72126a09367694dc705c397555f2cd012f1b` | Registered checkout |
| agda-tensor-geometry | `d3cd429d6095f628763f1ea726f467668e201e43` | Checkout |

## Check

Run from the agda-tensor-geometry checkout. Set `LIBRARY_FILE` to the absolute path of the library list. The wrapper supplies the safety flags for every invocation.

```sh
wrapper=$(mktemp)
printf '%s\n' '#!/bin/sh' 'exec agda --safe --without-K "$@"' > "$wrapper"
chmod +x "$wrapper"
scripts/check-all.sh "$LIBRARY_FILE" "$wrapper" check-all.log
```

The script checks modules sequentially with a 300 s timeout and an 8 GiB heap limit per module. The log records the Agda version, revision, elapsed seconds and result for each module. Compare the successful paths with the tracked sources at the recorded revision.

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

## Individual index checks

The five modules added between the aggregate and `2ae54082154734bc403e38657bb582415a1be80d` passed separately with the same dependencies and wrapper.

```sh
for module in Group/ExactIndex Group/ImageQuotient Group/IndexSequence Arithmetic/IndexCorrection Arithmetic/IndexCorrectionExample
do
  timeout 300 "$wrapper" --library-file="$LIBRARY_FILE" "src/$module.agda" +RTS -M8G -RTS || exit
done
```

## Saturation and matrix correction checks

At `ce24c8e190278b67307415eb0168184040d4bc4e`, all ten source files changed since `2ae5408` and two downstream examples passed individually. Use the same dependencies and wrapper.

```sh
for f in $(git diff --name-only 2ae5408 ce24c8e -- src) src/Arithmetic/SmithImageExample.agda src/Arithmetic/PrimePowerImageExample.agda
do
  timeout 300 "$wrapper" --library-file="$LIBRARY_FILE" "$f" +RTS -M8G -RTS || exit
done
```

## Subsequent individual checks

After the aggregate, `Matrix.MinorSelection` passed at `7c1286e` and `Arithmetic.WeightedKernel` passed at `c40c024`. Repeat at the latter revision with the same library list.

```sh
for f in src/Matrix/MinorSelection.agda src/Arithmetic/WeightedKernel.agda
do
  timeout 300 "$wrapper" --library-file="$LIBRARY_FILE" "$f" +RTS -M8G -RTS || exit
done
```

At `c29a342`, the following command checks the rank and Hadamard examples with their imports. The aggregate above predates these proofs.

```sh
timeout 300 "$wrapper" --library-file="$LIBRARY_FILE" src/Arithmetic/SmithMinorExample.agda +RTS -M8G -RTS
```

## Rebuild of branch `atg13-hn-metric` (Agda 2.10.0)

All 364 modules under `src` passed at `4096b30dceb4fd2a0023a47a80679ba539ff2b07`; all 398 modules passed at `d1cf33f`; all 416 modules passed at `6ef9ea0`; all 428 modules passed at `27dee17` (same command and dependency revisions), one module per invocation, with `--safe --without-K --no-libraries`, a 300 s timeout and an 8 GiB heap limit. Source roots, in order:

```sh
agda --safe --without-K --no-libraries -WnoUnsupportedIndexedMatch \
  -i src -i $LINEAR_ALGEBRA/src -i $NUMBER_THEORY/src \
  -i $STDLIB/src -i $PROBABILITY/src -i $POLYNOMIAL/src  src/Some/Module.agda +RTS -M8G -RTS
```

| Root | Revision |
|---|---|
| agda-linear-algebra (`atg12-compound`) | `e782891957397d1605229bca09b79e58434ef03c` |
| agda-number-theory (`atg-migration`) | `d5c3dd27a2bfdd1c96dfde55f1f7d1925d45b953` |

`agda-number-theory` is required: 30 modules (`Arithmetic.IndexCorrection*`, `MatrixCorrection*`, `Smith*`, `ModularCokernel*`, `IntegerDwork*`, `IntegerFermat`, `IntegerValuation`, `PrimePowerImage*`, `ShtukaBudget`, `AdelicComparison`) import `NumberTheory.Valuation` and fail with "module not found" without it. Check modules sequentially; Agda must not run concurrently with another heavy job.

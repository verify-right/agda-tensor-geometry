{-# OPTIONS --safe --without-K #-}
-- Eto, Lemma A.5 (`PreflatTriangleBound`) for any preflat over `PrimeVec G`, G a neutral ordered group.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Hypothesis: `Arch`, the Archimedean comparison (`LinearOverhead.Archimedean`) of the
-- vector monoid `PrimeVec`. Rad itself is Archimedean (`RadicalArchimedean`); no module
-- lifts this to prime-exponent vectors.
--
-- Stated at a neutral G, as in `PreflatCroftonInstance`; instantiating `Pf` at `fracOrdered Rad`
-- with `GeomWiringRad.croftonPreflat-Rad` exhausts 6 GB (see reports/geometry-wiring-blocker.md).
module Arithmetic.PreflatTriangleGeneric where

open import Arithmetic.OrderedAbGroup using (OrderedAbGroup)
import Arithmetic.PrimeVec as PV
import Arithmetic.PrimeVecCarrier as PC
import Arithmetic.PreflatTriangleBound as TB
import Arithmetic.PreflatPosition 2 as PPos
import Arithmetic.LinearOverhead
open import Arithmetic.Preflat using (module Over)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 2 using (world; Obj)
open import Arithmetic.ConvexSplit using (Point)
open import Relation.Binary.Structures using (IsPartialOrder)

module Generic (G : OrderedAbGroup) where
  open PV G
  open PC G
  module Pf (wirePlace : Point → Point → PPos.Place Point) (wireT : Point → Point → Obj) (len : Point → Point → Vec) where
    module Tri
      (P : Over.Preflat vecMonoid _≤v_ vec-isPartialOrder ⊕-mono-≤v ⊕-cancelˡ world
             (PPos.Place Point) PPos.Hom Point PPos._∘ʰ_ PPos.push∗ wirePlace wireT len)
      (y : PPos.Place Point)
      (Arch : Arithmetic.LinearOverhead.Archimedean vecMonoid _≤v_
                (IsPartialOrder.reflexive vec-isPartialOrder) (IsPartialOrder.trans vec-isPartialOrder) ⊕-mono-≤v) where
      open TB.Bound vecMonoid _≤v_ vec-isPartialOrder ⊕-mono-≤v ⊕-cancelˡ
        (PPos.Place Point) PPos.Hom Point PPos._∘ʰ_ PPos.push∗ wirePlace wireT len P y
      open WithArch Arch public using (L; δ; triangle-bound; perimeter)

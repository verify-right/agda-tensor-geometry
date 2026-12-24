{-# OPTIONS --safe --without-K #-}
-- `Pair`, `Diminishing` and `Sub` of the Euclidean hull-polygon width wL, unconditionally.
--
-- Arithmetic.EuclidSupplierPair.euclid-supplier gives a calibration certificate for every
-- instance C, x, y, so Arithmetic.EuclidPairDir.euclid-pairD holds without hypotheses.
-- That is `Pair` (Arithmetic.DiminishingFromPair), which implies `Diminishing`
-- (pair→diminishing) and `Sub` (Arithmetic.SubFromDiminishing.sub-from-diminishing).
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
module Arithmetic.EuclidSub (K : OrderedDomain) (E : Embedding K)
  (ℓ : Point → OrderedDomain.Carrier K) (isℓ : ∀ e → Lengths.IsLenK K E e (ℓ e)) where

private module Len = Lengths K E
open import Arithmetic.EuclidSupplierPair K E ℓ isℓ
import Arithmetic.DiminishingFromPair Len.group as DP
import Arithmetic.SubFromDiminishing Len.group as SD
import Arithmetic.WListPrice Len.group Len.lengths Len.scaling distribK Len.homogeneous ℓ isℓ as WP
open import Data.Product.Base using (proj₁; proj₂)

PairE : DP.Pair WP.wL WP.wL-members
PairE {C} {x} {y} b∈C = euclid-pairD {C} {x} {y} {proj₁ (euclid-supplier C x y)} (proj₂ (euclid-supplier C x y)) b∈C

DiminishingE : WP.Diminishing
DiminishingE = DP.pair→diminishing WP.wL WP.wL-members PairE

SubE : WP.Sub
SubE = SD.sub-from-diminishing WP.wL WP.wL-members DiminishingE

{-# OPTIONS --safe --without-K #-}
-- `euclid-supplier`: a calibration certificate exists for every instance of the Euclidean
-- one-point submodularity, so `euclid-pairD` holds unconditionally.
--
--   euclid-supplier : ∀ C x y → ∃ D, EuclidCalibrationD C x y D
--
-- ℓ is the Euclidean length in the ordered domain K (ℓ e ≥ 0, ℓ e² = ι ‖e‖²), directions of D
-- lie in K² (Arithmetic.EuclidSupplier, Arithmetic.EuclidChords). Constructive; no search.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
module Arithmetic.EuclidSupplierPair (K : OrderedDomain) (E : Embedding K)
  (ℓ : Point → OrderedDomain.Carrier K) (isℓ : ∀ e → Lengths.IsLenK K E e (ℓ e)) where

private module Len = Lengths K E
import Arithmetic.EuclidSupplier K E as S
open import Arithmetic.EuclidPairDir K E Len.lengths Len.homogeneous ℓ isℓ public
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.ProjectionChain using (Polygon; edges)
open import Arithmetic.ZonogonWidthDir K E using (WeightsD; cabD; NonNegD)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)

private
  Cal : WeightsD → Polygon → Set
  Cal D Pg = All (λ e → cabD D e ≡ ℓ e) (edges Pg)

  polysOf : List Point → List Polygon
  polysOf [] = []
  polysOf (z ∷ zs) = HullRep.poly (hullPolygon z zs) ∷ []

  cal-of : ∀ {D} A → All (Cal D) (polysOf A) → CalOn D A
  cal-of [] _ = tt
  cal-of (z ∷ zs) (c ∷ []) = c

  -- Polygon-free bookkeeping, generic in the lists of polygons.
  split4 : ∀ {D} (A B C′ D′ : List Polygon) → All (Cal D) (A ++ B ++ C′ ++ D′) →
    All (Cal D) A × All (Cal D) B × All (Cal D) C′ × All (Cal D) D′
  split4 A B C′ D′ c with AllP.++⁻ A c
  ... | a , r with AllP.++⁻ B r
  ...   | b , r′ with AllP.++⁻ C′ r′
  ...     | c′ , d′ = a , b , c′ , d′

  finish : ∀ C x y → (∃ λ D → NonNegD D × All (Cal D) (polysOf C ++ polysOf (x ∷ C) ++ polysOf (y ∷ C) ++ polysOf (x ∷ y ∷ C))) →
    ∃ λ D → EuclidCalibrationD C x y D
  finish C x y (D , nd , cal) = D , record
    { nonneg = nd ; cal-C = cal-of {D} C c₀ ; cal-xC = cal-of {D} (x ∷ C) c₁ ; cal-yC = cal-of {D} (y ∷ C) c₂ ; cal-xyC = cal-of {D} (x ∷ y ∷ C) c₃ }
    where
    parts = split4 {D} (polysOf C) (polysOf (x ∷ C)) (polysOf (y ∷ C)) (polysOf (x ∷ y ∷ C)) cal
    c₀ = proj₁ parts
    c₁ = proj₁ (proj₂ parts)
    c₂ = proj₁ (proj₂ (proj₂ parts))
    c₃ = proj₂ (proj₂ (proj₂ parts))

euclid-supplier : ∀ C x y → ∃ λ D → EuclidCalibrationD C x y D
euclid-supplier C x y = finish C x y (S.supplier-polys ℓ isℓ (polysOf C ++ polysOf (x ∷ C) ++ polysOf (y ∷ C) ++ polysOf (x ∷ y ∷ C)))

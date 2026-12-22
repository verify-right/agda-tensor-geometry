{-# OPTIONS --safe --without-K #-}
-- A concrete instance of Arithmetic.SegmentWidth.hull-span: endpoints
-- X = (2, 2) and Y = (8, 8), coefficient vector c = (1, 1), and a hull
-- containing the two endpoint sites together with the interior site
-- Z = (5, 5) at weights 1, 1 and denominator 2 (the midpoint). The
-- span equals the absolute endpoint difference ∣ dot c X - dot c Y ∣ = 12.
module Arithmetic.SegmentWidthExample where

open import Arithmetic.SegmentExtrema using (dot)
open import Arithmetic.SegmentWidth using (siteX; siteY; hull-span)
import Arithmetic.ProjectionHull as PH

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; ∣_∣)
open import Data.List.Base using ([]) renaming (_∷_ to _∷ₗ_)
open import Data.List.NonEmpty using (_∷_; toList)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

X Y c : Fin 2 → ℤ
X _ = + 2
Y _ = + 8
c _ = + 1

-- The interior site at the midpoint Z = (5, 5), weights 1, 1,
-- denominator 2: + 2 * Z i ≡ + 1 * X i + + 1 * Y i reduces to + 10 ≡ + 10.
interiorSite : PH.Site c X Y
interiorSite = PH.site Z 1 1 2 refl (λ ()) combo
  where
  Z : Fin 2 → ℤ
  Z _ = + 5

  combo : ∀ i → (+ 2) * Z i ≡ (+ 1) * X i + (+ 1) * Y i
  combo _ = refl

-- The hull: the site at X, the interior site, and the site at Y.
hull : PH.Hull c X Y
hull = siteX X Y c ∷ (interiorSite ∷ₗ (siteY X Y c ∷ₗ []))

hasX : Any (siteX X Y c ≡_) (toList hull)
hasX = here refl

hasY : Any (siteY X Y c ≡_) (toList hull)
hasY = there (there (here refl))

-- The span of the hull is the absolute endpoint difference.
span-example : PH.maxProj c X Y hull - PH.minProj c X Y hull ≡
               + ∣ dot c X - dot c Y ∣
span-example = hull-span X Y c hull hasX hasY

-- Both sides compute to + 12.
span-value : PH.maxProj c X Y hull - PH.minProj c X Y hull ≡ + 12
span-value = refl

abs-value : + ∣ dot c X - dot c Y ∣ ≡ + 12
abs-value = refl

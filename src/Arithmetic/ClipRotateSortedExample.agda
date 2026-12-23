{-# OPTIONS --safe --without-K #-}
-- The segment (1,0), (−1,0) in direction u = (1,0): the sorted rotation has
-- falling block (−1,0) and rising block (1,0), each trivially sorted.
module Arithmetic.ClipRotateSortedExample where

open import Arithmetic.ClipRotateSorted
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ProjectionChain using (segment; Polygon)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)
open import Data.Sum.Base using (inj₂)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

seg : Polygon
seg = segment (1ℚ , 0ℚ) (inj₂ (refl , Q.positive⁻¹ _))

srot : SortedRotation seg (1ℚ , 0ℚ)
srot = sorted-rotation seg (1ℚ , 0ℚ)

-- The falling block is the single edge (−1,0), so D-sorted is the one-element proof.
falling-block : Rotation.D (SortedRotation.base srot) ≡ ((- 1ℚ) , - 0ℚ) ∷ []
falling-block = refl

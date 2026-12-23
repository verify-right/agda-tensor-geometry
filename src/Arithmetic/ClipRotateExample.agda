{-# OPTIONS --safe --without-K #-}
-- The segment (1,0), (−1,0) in direction u = (1,0): the rotation starts at the
-- right end, with falling block (−1,0) and rising block (1,0).
module Arithmetic.ClipRotateExample where

open import Arithmetic.ClipRotate
open import Arithmetic.ProjectionChain using (segment; Polygon)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

seg : Polygon
seg = segment (1ℚ , 0ℚ) (Data.Sum.Base.inj₂ (refl , Data.Rational.Properties.positive⁻¹ _))
  where open import Data.Sum.Base
        import Data.Rational.Properties

rot : Rotation seg (1ℚ , 0ℚ)
rot = rotation seg (1ℚ , 0ℚ)

-- The falling block of the rotation is the edge (−1,0).
falling-block : Rotation.D rot ≡ ((- 1ℚ) , - 0ℚ) ∷ []
falling-block = refl

{-# OPTIONS --safe --without-K #-}
-- The walk (1,0), (0,2) from the origin ends at (1,2), the sum of its edges.
module Arithmetic.ClipWalkExample where

open import Arithmetic.ClipExit using (Walk)
open import Arithmetic.ClipWalk
open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  1ℚ′ 2ℚ : ℚ
  1ℚ′ = (+ 1) / 1
  2ℚ = (+ 2) / 1

E₀ : List (ℚ × ℚ)
E₀ = (1ℚ′ , 0ℚ) ∷ (0ℚ , 2ℚ) ∷ []

w : Walk (0ℚ , 0ℚ) E₀ (add (0ℚ , 0ℚ) (sumV E₀))
w = walk-total (0ℚ , 0ℚ) E₀

end-is-sum : add (0ℚ , 0ℚ) (sumV E₀) ≡ (1ℚ′ , 2ℚ)
end-is-sum = refl

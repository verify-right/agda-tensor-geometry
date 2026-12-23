{-# OPTIONS --safe --without-K #-}
-- Unit square, u = (1,1): h(u) = 2, h(−u) = 0, ½ Σ|⟨u,eᵢ⟩| = 2.
module Arithmetic.PolygonWidthIdentityExample where

open import Arithmetic.PolygonWidthIdentity
open import Arithmetic.ProjectionChain
open import Arithmetic.ProjectionChainExample
open import Data.Rational.Base using (ℚ; _+_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

h-square : h square (zero , zero) (one , one) ≡ two
h-square = refl

h-square-neg : h square (zero , zero) (neg (one , one)) ≡ zero
h-square-neg = refl

square-width : h square (zero , zero) (one , one) + h square (zero , zero) (neg (one , one)) ≡ two
square-width = width-identity-check
  where width-identity-check = refl

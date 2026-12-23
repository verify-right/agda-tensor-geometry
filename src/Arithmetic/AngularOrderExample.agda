{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.AngularOrder: the vectors (1,0), (1,1),
-- (0,1) are angle-sorted, and transitivity yields the outer pair.
module Arithmetic.AngularOrderExample where

open import Arithmetic.AngularOrder
open import Arithmetic.ProjectionChain using (Upper; Sorted)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _<_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

one : ℚ
one = (+ 1) / 1

0<one : 0ℚ < one
0<one = Q.positive⁻¹ one

upper-e₁ : Upper (one , 0ℚ)
upper-e₁ = inj₂ (refl , 0<one)

upper-d : Upper (one , one)
upper-d = inj₁ 0<one

upper-e₂ : Upper (0ℚ , one)
upper-e₂ = inj₁ 0<one

outer : Sorted (one , 0ℚ) (0ℚ , one)
outer = sorted-trans upper-e₁ upper-d upper-e₂ (Q.nonNegative⁻¹ one) (Q.nonNegative⁻¹ one)

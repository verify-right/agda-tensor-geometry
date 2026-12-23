{-# OPTIONS --safe --without-K #-}
-- srk(Δ_d) = d over ℚ: `diagonal≤` and `diagonal-lower` combined.
module Tensor.SliceRankLowerExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; 1/_; ≢-nonZero)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Data.Rational.Properties using (+-*-commutativeRing; _≟_; *-inverseʳ)
open import Data.Product.Base using (Σ; _,_)
inv : ∀ x → x ≢ 0ℚ → Σ ℚ (λ y → x * y ≡ 1ℚ)
inv x nz = let instance _ = ≢-nonZero nz in 1/ x , *-inverseʳ x

open import Tensor.SliceRankLower +-*-commutativeRing
  (λ x → x ≟ 0ℚ) inv (λ ())
open import Tensor.SliceRank (CommutativeRing.semiring +-*-commutativeRing)

-- The slice rank of Δ₃ over ℚ is exactly 3.
srk-Δ₃ : SliceRank (Δ 3) 3
srk-Δ₃ = diagonal≤ 3 , diagonal-lower-from
  where diagonal-lower-from = λ s → diagonal-lower s 3

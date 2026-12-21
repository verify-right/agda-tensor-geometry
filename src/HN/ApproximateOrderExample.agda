{-# OPTIONS --safe --without-K #-}
module HN.ApproximateOrderExample where

open import Lattice.ValuedExample using (L; chain)
open import HN.ApproximateOrder L
open import Lattice.Valued L using (rel)
open import Data.Integer.Base using (+_; 0ℤ; _*_; +≤+; +<+) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as Z
open import Data.Nat.Base using (z≤n; s≤s; _⊓_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

open Scores chain (λ _ → 0ℤ) (λ _ _ → Z.≤-refl)

sharp : (+ 2) * + rel chain 3 1 ≤ᶻ + 4
sharp = bound 0ℤ (+ 2) 3 1 0ℤ (+ 4) Z.≤-refl Z.≤-refl

ordered : 1 ⊓ 3 ≡ 1
ordered = inclusion (λ _ eq → eq) 0ℤ (+ 2) 1 3 0ℤ (+ 1)
  (+≤+ z≤n) (+<+ (s≤s (s≤s z≤n))) Z.≤-refl (Z.≤-step Z.≤-refl)

-- At equality of error and parameter gap, the upper candidate can be smaller.
boundary : (+ 1) * + rel chain 1 0 ≤ᶻ + 1
boundary = bound 0ℤ (+ 1) 1 0 0ℤ (+ 1) Z.≤-refl Z.≤-refl

fails : 1 ⊓ 0 ≢ 1
fails ()

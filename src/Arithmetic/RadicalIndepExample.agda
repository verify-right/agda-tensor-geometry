{-# OPTIONS --safe --without-K #-}
module Arithmetic.RadicalIndepExample where

open import Arithmetic.RadicalIndep
open import Arithmetic.Squarefree using (SqFree; sf; sf-squarefree)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

-- √(sf 2) = √2 is irrational: a² = 2 b² forces a = b = 0.
sqrt2-irrational : ∀ a b → a * a ≡ ℕ→ℚ (sf 2 (λ ())) * (b * b) → a ≡ 0ℚ × b ≡ 0ℚ
sqrt2-irrational = indep-ℚ (sf-squarefree 2 (λ ())) (λ ()) (λ ())

-- √(sf 6) = √6 is irrational.
sqrt6-irrational : ∀ a b → a * a ≡ ℕ→ℚ (sf 6 (λ ())) * (b * b) → a ≡ 0ℚ × b ≡ 0ℚ
sqrt6-irrational = indep-ℚ (sf-squarefree 6 (λ ())) (λ ()) (λ ())

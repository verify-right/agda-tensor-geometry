{-# OPTIONS --safe --without-K #-}
module Arithmetic.SquareAlphabetPriceExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Arithmetic.LinearOverheadExample using (charge; groups; counts; repeat)
open import Arithmetic.SquareAlphabetPrice N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤

mono : ∀ {i j} → i ≤ j → charge i ≤ charge j
mono z≤n = z≤n
mono (s≤s _) = s≤s z≤n

open Cost charge groups mono counts (λ {a} {b} {d} → N.+-cancelʳ-≤ d a b)

-- The singleton alphabet has zero charge at every positive power.
singleton : wire 1 ≤ 0
singleton = lower 1 0 growth comparison
  where
  open import Algebra.Properties.CommutativeMonoid.Mult N.+-0-commutativeMonoid using (_×_)
  open import Data.Nat.Base using (_^_; _+_; _*_; _∸_)
  growth : ∀ i → (suc i × wire 1) ≤ wire (1 ^ suc i)
  growth i rewrite sym (repeat i 0) | N.*-zeroʳ i = z≤n

  one : ∀ i → 1 ^ i ≡ 1
  one zero = refl
  one (suc i) rewrite one i = refl

  comparison : ∀ i → let r = 1 ^ suc i in
    wire r + wire r ≤ (suc i × 0) + wire (4 * r ∸ 3)
  comparison i rewrite one (suc i) = z≤n

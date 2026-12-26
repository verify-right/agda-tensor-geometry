{-# OPTIONS --safe --without-K #-}
-- Regression: slices of pivot counts (2,0,1,1): R = 4, support 3, maximum 2, so R = 4 ≤ 3·2 = 6.
module Arithmetic.PairwiseCountExample where

open import Data.Nat.Base using (ℕ; _≤_; _*_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (refl; _≡_)
import Data.Nat.Properties as ℕP
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum)
open import Arithmetic.PairwiseCount

r : Fin 4 → ℕ
r zero = 2
r (suc zero) = 0
r (suc (suc zero)) = 1
r (suc (suc (suc zero))) = 1

ex : PairwiseExtraction r 2 3
ex = record { wide = w ; tall = ≤-refl′ }
  where
    w : ∀ i → r i ≤ 2
    w zero = s≤s (s≤s z≤n)
    w (suc zero) = z≤n
    w (suc (suc zero)) = s≤s z≤n
    w (suc (suc (suc zero))) = s≤s z≤n
    ≤-refl′ : sum (supp r) ≤ 3
    ≤-refl′ = s≤s (s≤s (s≤s z≤n))

bound : sum r ≤ 3 * 2
bound = pairwise-bound ex

-- Computation: the sum is exactly 4.
sum-r : sum r ≡ 4
sum-r = refl

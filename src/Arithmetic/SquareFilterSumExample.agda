{-# OPTIONS --safe --without-K #-}
module Arithmetic.SquareFilterSumExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (sum)
open import Arithmetic.SquareFilterSum

open Product +-*-commutativeSemiring

f g : Fin 2 → ℕ
f zero       = 1
f (suc zero) = 2
f (suc (suc ()))
g zero       = 3
g (suc zero) = 4
g (suc (suc ()))

-- (1 + 2 + 0)(3 + 4 + 0) = 21, computed as the double sum.
value : sum {2} (λ i → sum {2} (λ j → f i * g j)) ≡ 21
value = refl

factored : sum {2} (λ i → sum {2} (λ j → f i * g j)) ≡ sum f * sum g
factored = separate f g

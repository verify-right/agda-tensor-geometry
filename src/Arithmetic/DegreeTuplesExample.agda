{-# OPTIONS --safe --without-K #-}
module Arithmetic.DegreeTuplesExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open CommutativeSemiring +-*-commutativeSemiring using (semiring)
open import Matrix.Base semiring using (sum)
open import Arithmetic.DegreeTuples +-*-commutativeSemiring

-- cap = 1, one remaining digit: labels in Fin (2²) = Fin 4.
f : Fin 4 → ℕ
f zero                         = 1
f (suc zero)                   = 2
f (suc (suc zero))             = 3
f (suc (suc (suc zero)))       = 4
f (suc (suc (suc (suc ()))))

total : sum f ≡ 10
total = refl

-- The same sum, grouped by the head digit.
grouped : sum {4} f ≡ sum {2} (λ h → sum {2} (λ t → f (combine {2} {2} h t)))
grouped = reindex 1 1 f

index : Fin 4
index = suc (suc zero)

round : combine (proj₁ (split 1 1 index)) (proj₂ (split 1 1 index)) ≡ index
round = join-split 1 1 index

parts : split 1 1 (combine {2} {2} (suc zero) zero) ≡ (suc zero , zero)
parts = split-join 1 1 (suc zero) zero

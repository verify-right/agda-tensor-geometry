{-# OPTIONS --safe --without-K #-}
-- q = 2, L = 2 over ℕ. node-sum is the general identity; this f computes.
-- f is 1, 4 on row zero and 7, 10 on row suc zero, so the selected row is 7 + 10.
module Arithmetic.SquareSumActionExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (sum)
open import Arithmetic.SquareSumAction +-*-commutativeSemiring using (packed)

f : Fin 2 → Fin 2 → ℕ
f zero     zero     = 1
f zero     (suc _)  = 4
f (suc _)  zero     = 7
f (suc _)  (suc _)  = 10

selected : sum (packed (suc zero) f) ≡ sum (f (suc zero))
selected = refl

selected-value : sum (packed (suc zero) f) ≡ 17
selected-value = refl

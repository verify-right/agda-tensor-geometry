{-# OPTIONS --safe --without-K #-}
-- Both sides of `padding` for f a = a², checked by computation.
module Arithmetic.FermionPaddingExample where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (toℕ)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base ℤP.+-*-semiring using (sum)
open import Arithmetic.FermionPadding using (term)

square : ℕ → ℤ
square a = + (a ℕ.* a)

-- L = 0: only a = 0 survives, and 0² = 0.
L0-H3 : sum {4} (λ a → term 0 square (toℕ a)) ≡ + 0
L0-H3 = refl

L0-H0 : sum {1} (λ a → term 0 square (toℕ a)) ≡ + 0
L0-H0 = refl

-- L = 2: 0 - 2·1 + 1·4 = 2, with the terms a = 3, 4 equal to 0.
L2-H4 : sum {5} (λ a → term 2 square (toℕ a)) ≡ + 2
L2-H4 = refl

L2-H2 : sum {3} (λ a → term 2 square (toℕ a)) ≡ + 2
L2-H2 = refl

-- The hypothesis L ≤ H is needed: H = 1 < L = 2 drops the term a = 2.
L2-H1 : sum {2} (λ a → term 2 square (toℕ a)) ≡ -[1+ 1 ]
L2-H1 = refl

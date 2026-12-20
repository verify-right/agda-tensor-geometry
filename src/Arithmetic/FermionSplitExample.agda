{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionSplitExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.FermionSplit +-*-commutativeRing
open Grade 2 1

private
  u : Fin 2 → ℤ
  u zero = + 3
  u (suc zero) = + 5

-- Basis 0 contains mode 0. Basis 1 omits it.
vacant : A u zero (suc zero) (suc zero) ≡ + 3
vacant = refl

occupied : B u zero zero zero ≡ + 3
occupied = refl

-- Off the diagonal the two channels cancel.
exchange-A : A u zero (suc zero) zero ≡ -[1+ 4 ]
exchange-A = refl

exchange-B : B u zero (suc zero) zero ≡ + 5
exchange-B = refl

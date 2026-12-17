{-# OPTIONS --safe --without-K #-}
module Arithmetic.PrimePowerImageExample where

open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Fin.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.Valuation 0 using (factorize)
open import Arithmetic.PrimePowerImage 0 (from-yes (prime? 2))

-- Multiplication by -4 has one output modulo 4 and two modulo 8.
private
  module A = Nonzero -[1+ 3 ] (factorize 4) 2
  module B = Nonzero -[1+ 3 ] (factorize 4) 3
  module C = Zero 3

  collapsed : A.index -[1+ 2 ] ≡ (zero {0})
  collapsed = refl

  odd : B.index -[1+ 2 ] ≡ (suc (zero {0}))
  odd = refl

  even : B.index (+ 6) ≡ (zero {1})
  even = refl

  constant : C.index (+ 7) ≡ (zero {0})
  constant = refl

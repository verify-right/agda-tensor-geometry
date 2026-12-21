{-# OPTIONS --safe --without-K #-}
-- On Fin 2 the identity entry off the diagonal is 0, and so is the supply
-- entry for h = 0, h′ = 1, whatever the centre matrix is.
module Arithmetic.SquareOffDiagonalExample where

open import Data.Nat.Base using (_*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≢_; _≡_; refl)
open import Algebra.Bundles using (module CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (semiring)
open import Matrix.Base semiring using (Matrix; I)
open import Arithmetic.SquareWireSupply semiring using (supply-entry)
open import Arithmetic.SquareOffDiagonal semiring

C : Matrix 2 2
C _ _ = 0

h₀ : Fin 2
h₀ = zero {1}

h₁ : Fin 2
h₁ = suc (zero {0})

k₀ : Fin 2
k₀ = zero {1}

z : Fin 1
z = zero {0}

distinct : h₀ ≢ h₁
distinct ()

off-wire : I h₀ h₁ ≡ 0
off-wire = refl

off : supply-entry C h₀ h₁ k₀ k₀ z z z z z z ≡ 0
off = supply-off-left C distinct k₀ k₀ z z z z z z

acted : 5 * supply-entry C h₀ h₁ k₀ k₀ z z z z z z ≡ 0
acted = action-off C {h = h₀} {h′ = h₁} {k = k₀} {k′ = k₀}
  z z z z z z (inj₁ distinct) 5

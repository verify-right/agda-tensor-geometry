{-# OPTIONS --safe --without-K #-}
module Arithmetic.SmithMinorExample where

open import Data.Integer.Base using (+_)
open import Data.Integer.Divisibility.Signed using (_∣_)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (_≤_)
open import Data.Product.Base using (∃)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Integer.Smith using (smith)
open import Arithmetic.SmithMinor using (module Certificate)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

private
  A : Matrix 2 3
  A zero zero = + 2
  A (suc zero) (suc zero) = + 3
  A (suc zero) (suc (suc zero)) = + 5
  A _ _ = + 0

  module C = Certificate (smith A)

  first last : Fin 2 → Fin 3
  first zero = zero
  first (suc zero) = suc zero
  last zero = zero
  last (suc zero) = suc (suc zero)

-- The nonzero ordered maximal minors have absolute values 6 and 10.
pivot-product : C.d ≡ 2
pivot-product = refl

six : + 2 ∣ + 6
six = C.minor (λ i → i) first

ten : + 2 ∣ + 10
ten = C.minor (λ i → i) last

height : 2 ≤ 6
height = C.bound (λ i → i) first (λ ())

witness : ∃ λ (i : Fin 2 → Fin 2) → ∃ λ (j : Fin 2 → Fin 3) → det (λ a b → A (i a) (j b)) ≢ + 0
witness = C.nonzero

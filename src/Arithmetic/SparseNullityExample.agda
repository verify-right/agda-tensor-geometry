{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₅ the 1 × 2 matrix (2 0) has nullity 1: its kernel is spanned by the second unit vector.
module Arithmetic.SparseNullityExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Fin.Properties using (_≟_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FinPrimeField 3 prime5 as F5
open F5 using (𝟘; 𝟙; reduce; isCommutativeRing; inverse; nontrivial)
open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (Matrix; module Solve)
open import Arithmetic.SparseNullity isCommutativeRing inverse nontrivial

H : Matrix 1 2
H zero zero = reduce 2
H zero (suc zero) = 𝟘

nullity-H : Solve.nullity H ≡ 1
nullity-H = sparse-nullity H (λ _ → zero) (λ _ → suc zero)
  (λ { zero zero → refl ; zero (suc zero) → refl })
  (λ { {zero} {zero} _ → refl })
  (λ { zero zero → refl })
  (λ { zero → inj₂ (zero , refl , λ ()) ; (suc zero) → inj₁ (zero , refl) })

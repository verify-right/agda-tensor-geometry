{-# OPTIONS --safe --without-K #-}
-- Example over ℤ, continuing `Matrix.SparseFactorExample`: M has a witness of grade (1 , 1). Folding M with
-- itself under ⊞ has grade (2 , 2); the Hadamard square has grade (1 , 2); the product M·M has grade (2 , 1).
module Matrix.SparseFactorObservationExample where

open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.SparseFactorExample using (M; ex)
open import Algebra.ResourceObservation
open import Matrix.SparseFactorObservation +-*-commutativeRing

c : Cert (SFObs 2 2) (SF-Additive 2 2)
c = cert M (1 , 1) (sf-cert ex)

two : Cert (SFObs 2 2) (SF-Additive 2 2)
two = foldC (SFObs 2 2) (SF-Additive 2 2) (c ∷ c ∷ [])

two-grade : Cert.grade two ≡ (2 , 2)
two-grade = refl

hadamard-grade : Observation.W (SFObs 2 2) _ (1 , 2)
hadamard-grade = Closed₂.compose (SF-Hadamard 2 2) (sf-cert ex) (sf-cert ex)
  where open import Algebra.ResourceObservation using (Closed₂)

product-grade : Observation.W (SFObs 2 2) _ (2 , 1)
product-grade = SF-Mult 2 2 2 (sf-cert ex) (sf-cert ex)

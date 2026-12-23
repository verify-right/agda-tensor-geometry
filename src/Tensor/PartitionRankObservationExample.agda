{-# OPTIONS --safe --without-K #-}
-- Example over 𝔽₂: the inner-product tensor has a witness of grade 1; two copies fold to grade 2; its
-- restriction keeps grade 1. The fold of the empty list is the zero tensor at grade 0.
module Tensor.PartitionRankObservationExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (i)
open import Tensor.PartitionRankExample using (ring; inner; inner-PR1)
open import Tensor.PartitionRankRestrictExample using (Λ)

private S = CommutativeRing.commutativeSemiring ring

open import Algebra.ResourceObservation
open import Tensor.PartitionRankObservation S

c : Cert (PRObs _) (PR-Additive _)
c = cert inner 1 (pr-cert inner-PR1)

two : Cert (PRObs _) (PR-Additive _)
two = foldC (PRObs _) (PR-Additive _) (c ∷ c ∷ [])

two-grade : Cert.grade two ≡ 2
two-grade = refl

-- Restriction keeps the grade.
restricted : Observation.W (PRObs _) _ 1
restricted = Closed₁.map (PR-Restriction Λ) (pr-cert inner-PR1)

{-# OPTIONS --safe --without-K #-}
-- Example over 𝔽₂: x₀x₁x₂ has a one-term witness (`Tensor.CylinderExample`). Two copies fold to grade 2 under
-- addition; the product of two copies has grade 1 · 1 = 1.
module Tensor.CylinderObservationExample where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Modular.Ring as M
open M 0 using (commutativeRing)
open import Algebra.ResourceObservation
open import Tensor.Cylinder commutativeRing using (Cyl; terms)
open import Tensor.CylinderObservation commutativeRing
open import Tensor.CylinderExample using (X; f) renaming (cert to f-cert)

c : Cert (CylObs X) (Cyl-Additive X)
c = cert f 1 (cyl-cert X f-cert)

two : Cert (CylObs X) (Cyl-Additive X)
two = foldC (CylObs X) (Cyl-Additive X) (c ∷ c ∷ [])

two-grade : Cert.grade two ≡ 2
two-grade = refl

square : Observation.W (CylObs X) _ 1
square = Closed₂.compose (Cyl-Mul X) (cyl-cert X f-cert) (cyl-cert X f-cert)

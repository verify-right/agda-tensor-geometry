{-# OPTIONS --safe --without-K #-}
-- Converse of `Tensor.LocalSubrank.local-subrank-easy` for oriented incidence matrices of two directed graphs.
--
-- Let A and B be the oriented incidence matrices of directed multigraphs on a common edge set (`srcA dstA`, `srcB dstB`),
-- mapped into R by a ring homomorphism f : ℤ → R.  If restrictions send T_w to πᵇ·Δ_d, and each w_e has order ≤ b or is
-- divisible by πᵇ⁺¹, then some set K of d edges has left inverses of A and of B on the columns K, and every w_e, e ∈ K, has order ≤ b
-- (`converse-incidence`).  There is no hypothesis on A and B: all minors of an incidence matrix are 0 or ±1
-- (`Matrix.IncidenceUnitMinored`).  Over ℤ₍ₚ₎ see `Tensor.LocalSubrankConverseIncidenceLocal`.
-- Not claimed: the converse "left inverse ⇒ forest" and the unoriented incidence matrix.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (Dec)
module Tensor.LocalSubrankConverseIncidence {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (π≉0 : CommutativeRing._≈_ R π (CommutativeRing.0# R) → ⊥)
  (nonunit : ∀ x → CommutativeRing._≈_ R (CommutativeRing._*_ R π x) (CommutativeRing.1# R) → ⊥)
  (domain : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.0# R)
          → CommutativeRing._≈_ R x (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R y (CommutativeRing.0# R))
  (zero? : ∀ x → Dec (CommutativeRing._≈_ R x (CommutativeRing.0# R)))
  (f : ℤ → CommutativeRing.Carrier R)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing +-*-commutativeRing) (CommutativeRing.rawRing R) f) where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Matrix.IncidenceMinors using (incidence)
import Matrix.IncidenceUnitMinored R f hom as IU
open import Tensor.LocalSubrankConverseUnit R π π≉0 nonunit domain zero? as CU

module _ {m₁ m₂ k d : ℕ} (srcA dstA : Fin k → Fin m₁) (srcB dstB : Fin k → Fin m₂) where

  incA : Fin m₁ → Fin k → CommutativeRing.Carrier R
  incA i j = f (incidence srcA dstA i j)

  incB : Fin m₂ → Fin k → CommutativeRing.Carrier R
  incB i j = f (incidence srcB dstB i j)

  module _ b w cls LA M LB where
    converse-incidence = CU.converse-unit {m₁} {m₂} {k} {d} b incA incB w
      (IU.incidence-unit-minored srcA dstA) (IU.incidence-unit-minored srcB dstB) cls LA M LB

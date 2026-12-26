{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.IntersectionBasis` for the planes L₁ = {x + y + z = 0} and L₂ = {x = y} in ℤ³.
--   The columns of BU are (1,−1,0), (0,1,−1), and those of BV are (1,1,0), (0,0,1). Neither basis contains the
--   generator w = (1,1,−2) of L₁ ∩ L₂, and only the two left inverses are supplied.
--   covol² L₁ = 3 and covol² L₂ = 2, so covol²(sat(L₁ + L₂)) · covol²(L₁ ∩ L₂) ≤ 6. By hand, sat(L₁ + L₂) = ℤ³
--   and covol² w = 6, so equality holds: the normals (1,1,1) and (1,−1,0) are orthogonal.
-- The computed bases are kept abstract, because normalising the Smith forms is expensive.
module Arithmetic.IntersectionBasisExample where

open import Data.Nat.Base using (_≤_; _*_)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing) using (hcat)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (InSpan)
open import Arithmetic.Saturation using (Split)
open import Arithmetic.IntersectionBasis using (IntersectionBasis; Supermodular; supermodular-saturated)
open import Stuhler.IntegerCovolume using (covol²)

-1ℤ : ℤ
-1ℤ = -[1+ 0 ]

pair : ℤ → ℤ → Matrix 2 1
pair a b zero _ = a
pair a b (suc zero) _ = b

triple : ℤ → ℤ → ℤ → Matrix 3 1
triple a b c zero _ = a
triple a b c (suc zero) _ = b
triple a b c (suc (suc zero)) _ = c

BU BV : Matrix 3 2
BU = hcat (triple (+ 1) -1ℤ (+ 0)) (triple (+ 0) (+ 1) -1ℤ)
BV = hcat (triple (+ 1) (+ 1) (+ 0)) (triple (+ 0) (+ 0) (+ 1))

-- Coordinates (x, −z) on L₁ and (x, z) on L₂.
PU PV : Matrix 2 3
PU zero = λ j → triple (+ 1) (+ 0) (+ 0) j zero
PU (suc zero) = λ j → triple (+ 0) (+ 0) -1ℤ j zero
PV zero = λ j → triple (+ 1) (+ 0) (+ 0) j zero
PV (suc zero) = λ j → triple (+ 0) (+ 0) (+ 1) j zero

left-U : PU · BU ≋ I
left-U = λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl }

left-V : PV · BV ≋ I
left-V = λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl }

w : Matrix 3 1
w = triple (+ 1) (+ 1) -[1+ 1 ]

-- w = 1·(1,−1,0) + 2·(0,1,−1) = 1·(1,1,0) − 2·(0,0,1), so every basis of the intersection generates w.
line : ∀ (K : IntersectionBasis BU BV) → InSpan (IntersectionBasis.W K) w
line K = IntersectionBasis.meets K w
  (pair (+ 1) (+ 2) , λ { zero zero → refl ; (suc zero) zero → refl ; (suc (suc zero)) zero → refl })
  (pair (+ 1) -[1+ 1 ] , λ { zero zero → refl ; (suc zero) zero → refl ; (suc (suc zero)) zero → refl })

plane-values : covol² BU * covol² BV ≡ 6
plane-values = refl

-- covol²(sat(L₁ + L₂)) · covol²(L₁ ∩ L₂) ≤ 6.
result : ∃ λ (K : IntersectionBasis BU BV) → ∃ λ r → ∃ λ (S : Split (hcat BU BV) r) →
  covol² (Split.J S) * covol² (IntersectionBasis.W K) ≤ 6
result = bound plane-values (supermodular-saturated BU BV PU PV left-U left-V)
  where
  -- Stated for an arbitrary bound, so that the computed bases are not normalised.
  bound : ∀ {d} → covol² BU * covol² BV ≡ d →
    (∃ λ (K : IntersectionBasis BU BV) → Supermodular BU BV (IntersectionBasis.W K)) →
    ∃ λ (K : IntersectionBasis BU BV) → ∃ λ r → ∃ λ (S : Split (hcat BU BV) r) →
      covol² (Split.J S) * covol² (IntersectionBasis.W K) ≤ d
  bound e (K , r , S , h) = K , r , S , subst (covol² (Split.J S) * covol² (IntersectionBasis.W K) ≤_) e h

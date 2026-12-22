{-# OPTIONS --safe --without-K #-}
-- Two computations for Arithmetic.SingleSlotRestriction over ℤ with
-- list-polynomial coefficients (Polynomial.ListRing).
--
-- one-leg: a single leg has only one slot (slots 0 h ≡ 1), so the
--   zero-elsewhere hypothesis is vacuous and the restriction is immediate.
-- two-leg: two legs at degree 1 have two slots. Leg one carries X and leg
--   two carries the constant 1. The slot that puts degree 0 on the X leg
--   computes to zero on T; the other slot carries the whole coefficient.
module Arithmetic.SingleSlotRestrictionExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  R = Z.+-*-commutativeRing
  K = CommutativeRing.commutativeSemiring R

open import Polynomial.ListRing R using (polyRing; X; const; coeff)
private P = CommutativeRing.commutativeSemiring polyRing

import Tensor.Finite P as F
open import Tensor.Finite K using (Tensor; act)
open import Tensor.Restriction K using (Restricts)
open import Data.Product.Base using (proj₁; _,_)
open import Arithmetic.ListMapDegeneration R using (laws)
open import Arithmetic.MapCoefficient K P laws using (expand)
open import Arithmetic.SingleSlotRestriction K P laws using (ZeroElsewhere; single-slot)

------------------------------------------------------------------------
-- A single leg: one slot, no other slot to assume zero on.

T₁ : Tensor (1 ∷ [])
T₁ _ = + 3

As₁ : F.Maps (1 ∷ []) (1 ∷ [])
As₁ = (λ _ _ → const (+ 5)) F.∷ F.[]

-- Fin 1 has one inhabitant, so no s is distinct from it.
vacuous₁ : ZeroElsewhere 0 As₁ T₁ zero
vacuous₁ zero ne x = ⊥-elim (ne refl)

one-leg : Restricts T₁ _
one-leg = single-slot 0 As₁ T₁ zero vacuous₁

one-leg-value : coeff (F.act As₁ (λ i → const (T₁ i)) (zero , tt)) 0 ≡ + 15
one-leg-value = refl

------------------------------------------------------------------------
-- Two legs at degree 1: leg one carries X, leg two carries the constant 1.
-- The slot that assigns degree 0 to the X leg acts by zero; the other
-- slot carries the entire coefficient.

T₂ : Tensor (1 ∷ 1 ∷ [])
T₂ _ = + 3

As₂ : F.Maps (1 ∷ 1 ∷ []) (1 ∷ 1 ∷ [])
As₂ = (λ _ _ → X) F.∷ ((λ _ _ → const (+ 1)) F.∷ F.[])

dead : ∀ x → act (proj₁ (expand 1 As₂) zero) T₂ x ≡ + 0
dead (j , i , tt) = refl

zero-elsewhere₂ : ZeroElsewhere 1 As₂ T₂ (suc zero)
zero-elsewhere₂ zero ne x = dead x
zero-elsewhere₂ (suc zero) ne x = ⊥-elim (ne refl)

two-leg : Restricts T₂ _
two-leg = single-slot 1 As₂ T₂ (suc zero) zero-elsewhere₂

two-leg-value : coeff (F.act As₂ (λ i → const (T₂ i)) (zero , zero , tt)) 1 ≡ + 3
two-leg-value = refl

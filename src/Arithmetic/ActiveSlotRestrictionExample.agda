{-# OPTIONS --safe --without-K #-}
-- Three computations for Arithmetic.ActiveSlotRestriction over ℤ with
-- list-polynomial coefficients (Polynomial.ListRing).
--
-- one-leg: a single leg has only one slot (slots 0 h ≡ 1), so r = 1 with
--   e the identity on Fin 1; the exclusion hypothesis is vacuous.
-- two-leg: two legs at degree 1 have two slots. r = 1 selects the slot
--   that is not degree 0 on the X leg; that excluded slot acts by zero.
-- zero-copy: r = 0. e : Fin 0 → Fin 1 is the empty function, so the
--   hypothesis demands that the one slot act by zero on every output
--   (there is no i to exclude it with), and the restricted tensor is
--   ⟨ 0 ⟩⊗ T, the empty direct sum, restricting the zero function.
module Arithmetic.ActiveSlotRestrictionExample where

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
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)
open import Data.Product.Base using (proj₁; _,_)
open import Arithmetic.ListMapDegeneration R using (laws)
open import Arithmetic.MapCoefficient K P laws using (expand)
open import Arithmetic.ActiveSlotRestriction K P laws using (ZeroOutside; active-slot-restriction)

------------------------------------------------------------------------
-- A single leg: one slot, r = 1, e the identity on Fin 1. No slot lies
-- outside the image of e, so the hypothesis is vacuous.

T₁ : Tensor (1 ∷ [])
T₁ _ = + 3

As₁ : F.Maps (1 ∷ []) (1 ∷ [])
As₁ = (λ _ _ → const (+ 5)) F.∷ F.[]

e₁ : Fin 1 → Fin 1
e₁ zero = zero

e₁-inj : ∀ {i j} → e₁ i ≡ e₁ j → i ≡ j
e₁-inj {zero} {zero} _ = refl

vacuous₁ : ZeroOutside 0 As₁ T₁ e₁
vacuous₁ zero ne x = ⊥-elim (ne zero refl)

one-leg : Restricts (⟨ 1 ⟩⊗ T₁) _
one-leg = active-slot-restriction 0 As₁ T₁ e₁ e₁-inj vacuous₁

one-leg-value : coeff (F.act As₁ (λ i → const (T₁ i)) (zero , tt)) 0 ≡ + 15
one-leg-value = refl

------------------------------------------------------------------------
-- Two legs at degree 1: leg one carries X, leg two carries the constant 1.
-- r = 1 selects the slot that puts positive degree on the X leg; the
-- excluded slot (degree 0 on the X leg) acts by zero on T₂.

T₂ : Tensor (1 ∷ 1 ∷ [])
T₂ _ = + 3

As₂ : F.Maps (1 ∷ 1 ∷ []) (1 ∷ 1 ∷ [])
As₂ = (λ _ _ → X) F.∷ ((λ _ _ → const (+ 1)) F.∷ F.[])

dead : ∀ x → act (proj₁ (expand 1 As₂) zero) T₂ x ≡ + 0
dead (j , i , tt) = refl

e₂ : Fin 1 → Fin 2
e₂ zero = suc zero

e₂-inj : ∀ {i j} → e₂ i ≡ e₂ j → i ≡ j
e₂-inj {zero} {zero} _ = refl

zero-outside₂ : ZeroOutside 1 As₂ T₂ e₂
zero-outside₂ zero     ne x = dead x
zero-outside₂ (suc zero) ne x = ⊥-elim (ne zero refl)

two-leg : Restricts (⟨ 1 ⟩⊗ T₂) _
two-leg = active-slot-restriction 1 As₂ T₂ e₂ e₂-inj zero-outside₂

two-leg-value : coeff (F.act As₂ (λ i → const (T₂ i)) (zero , zero , tt)) 1 ≡ + 3
two-leg-value = refl

------------------------------------------------------------------------
-- Zero copies: r = 0. e : Fin 0 → Fin 1 is the empty function, so the
-- hypothesis must hold for every slot with no i to exclude it, forcing the
-- one slot itself to act by zero. ⟨ 0 ⟩⊗ T restricts the zero function.

T₃ : Tensor (1 ∷ [])
T₃ _ = + 3

As₃ : F.Maps (1 ∷ []) (1 ∷ [])
As₃ = (λ _ _ → const (+ 0)) F.∷ F.[]

e₃ : Fin 0 → Fin 1
e₃ ()

e₃-inj : ∀ {i j} → e₃ i ≡ e₃ j → i ≡ j
e₃-inj {()}

zero-outside₃ : ZeroOutside 0 As₃ T₃ e₃
zero-outside₃ zero ne (j , tt) = refl

zero-copy : Restricts (⟨ 0 ⟩⊗ T₃) _
zero-copy = active-slot-restriction 0 As₃ T₃ e₃ e₃-inj zero-outside₃

zero-copy-value : coeff (F.act As₃ (λ i → const (T₃ i)) (zero , tt)) 0 ≡ + 0
zero-copy-value = refl

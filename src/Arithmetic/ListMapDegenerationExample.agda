{-# OPTIONS --safe --without-K #-}
-- Extract a middle coefficient and the leading coefficient of every power.
module Arithmetic.ListMapDegenerationExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (1ℤ; +_)
import Data.Integer.Properties as Z
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base as N using (suc; _<_; s≤s)
open import Data.Fin.Base as Fin using ()
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
private
  R = Z.+-*-commutativeRing
  K = CommutativeRing.commutativeSemiring R
open import Polynomial.ListRing R using (polyRing; X; const; coeff)
private P = CommutativeRing.commutativeSemiring polyRing
import Tensor.Finite P as F
open import Tensor.Finite K using (Tensor)
open import Tensor.Restriction K using (Restricts)
open import Tensor.Legwise using (module Ops)
open Ops K using (power)
open import Arithmetic.ListMapDegeneration R using (laws; restrict)
open import Arithmetic.MapCoefficient K P laws using (extract)
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)

private
  T : Tensor (1 ∷ 1 ∷ [])
  T _ = + 3
  A B : F.Maps (1 ∷ 1 ∷ []) (1 ∷ 1 ∷ [])
  A = (λ _ _ → 1ℤ ∷ 1ℤ ∷ []) F.∷ ((λ _ _ → 1ℤ ∷ 1ℤ ∷ []) F.∷ F.[])
  B = (λ _ _ → X) F.∷ ((λ _ _ → const 1ℤ) F.∷ F.[])

-- Both degree choices contribute to [X] 3(1+X)², despite the constant 3.
middle : Restricts (⟨ 2 ⟩⊗ T) (λ x → coeff (F.act A (λ i → const (T i)) x) 1)
middle = extract 1 A T

six : coeff (F.act A (λ i → const (T i)) (Fin.zero , Fin.zero , tt)) 1 ≡ + 6
six = refl

-- For 3X the linear coefficient is leading, so it survives all powers.
all-powers : ∀ k → Restricts (⟨ suc (k N.* 1) N.^ 1 ⟩⊗ power T k) (power T k)
all-powers = restrict {h = 1} B T T λ _ → (λ { 0 _ → refl ; (suc i) (s≤s ()) }) , refl

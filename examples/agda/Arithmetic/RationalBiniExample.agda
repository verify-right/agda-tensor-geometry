{-# OPTIONS --safe --without-K #-}
-- A one-letter input is mapped to (t+t²,t−t²). Removing t and
-- extracting the constant recovers (1,1) from two synchronized copies.
module Arithmetic.RationalBiniExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Rational.Base using (0ℚ; 1ℚ; -_)
import Data.Rational.Properties as Q
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (zero; suc)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.RationalBini using (rational-bini)

private
  R = Q.+-*-commutativeRing
  S = CommutativeRing.commutativeSemiring R
open import Polynomial.ListRing R using (polyRing; Poly; const; coeff)
open import Polynomial.UnitNodeVanishing R using (Lt; coeff-length)
open import Tensor.Finite S using (Tensor; Index; act)
open import Tensor.Restriction S using (Restricts; maps; witness)
open import Tensor.Legwise using (module Ops)
open Ops S using (power)
open import Arithmetic.CopyRestriction S using (⟨_⟩⊗_)
import Tensor.Finite (CommutativeRing.commutativeSemiring polyRing) as P

private
  T : Tensor (1 ∷ [])
  T _ = 1ℚ
  U : Tensor (2 ∷ [])
  U _ = 1ℚ
  F : Index (2 ∷ []) → Poly
  F (zero , tt) = 1ℚ ∷ 1ℚ ∷ []
  F (suc zero , tt) = 1ℚ ∷ (- 1ℚ) ∷ []

  small : ∀ i → Lt 2 (F i)
  small (zero , tt) = coeff-length _
  small (suc zero , tt) = coeff-length _

  leading : ∀ i → coeff (F i) 0 ≡ 1ℚ
  leading (zero , tt) = refl
  leading (suc zero , tt) = refl

  M : P.Maps (2 ∷ []) (1 ∷ [])
  M = (λ i j → 0ℚ ∷ F (i , tt)) P.∷ P.[]

  expansion : P.act M (λ x → const (T x)) P.≈ᵗ (λ x → 0ℚ ∷ F x)
  expansion (i , tt) = CommutativeRing.trans polyRing
    (CommutativeRing.+-identityʳ polyRing _)
    (CommutativeRing.*-identityʳ polyRing (0ℚ ∷ F (i , tt)))

two-copies : Restricts (⟨ 2 ⟩⊗ power T 1) (power U 1)
two-copies = rational-bini T U F 1 1 small leading M expansion 1

read-second : act (maps two-copies) (⟨ 2 ⟩⊗ power T 1) (suc zero , tt) ≡ 1ℚ
read-second = witness two-copies (suc zero , tt)

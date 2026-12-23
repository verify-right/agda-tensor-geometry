{-# OPTIONS --safe --without-K #-}
-- Cauchy–Schwarz on the Boolean cube over ℚ, obtained from the
-- Fin-indexed theorem `Algebra.OrderedSums.cauchy-schwarz` through the
-- subset enumeration `Presentation.SubsetIndex`.
module Arithmetic.CubeCauchySchwarz where

open import Data.Nat.Base using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Rational.Base as Q using (ℚ; _≤_; _*_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; subst₂; sym; trans; cong; cong₂)
import Algebra.Bundles
open import Algebra.RationalOrder using (ordered; square-nonneg)
open import Algebra.Properties.Semiring.Sum (Algebra.Bundles.CommutativeRing.semiring QP.+-*-commutativeRing) using (sum)
open import Algebra.OrderedSums QP.+-*-commutativeRing ordered square-nonneg using (cauchy-schwarz)
open import Presentation.DeletionMatrix QP.+-*-commutativeRing using (sumV; sumV-cong)
open import Presentation.SubsetIndex using (enc; dec; dec-enc; module Sums)
open Sums QP.+-*-commutativeRing using (sum-dec)
open import Data.Fin.Subset using (Subset)

Σcube : ∀ {n} → (Subset n → ℚ) → ℚ
Σcube = sumV

private
  bridge : ∀ {n} (h : Subset n → ℚ) → sum {2 ^ n} (λ i → h (dec i)) ≡ sumV h
  bridge {n} h = trans (sum-dec {n} (λ i → h (dec i))) (sumV-cong {n} (λ V → cong h (dec-enc V)))

-- (Σₓ f g)² ≤ (Σₓ f²)(Σₓ g²)
cube-cauchy-schwarz : ∀ {n} (f g : Subset n → ℚ) →
  Σcube (λ x → f x * g x) * Σcube (λ x → f x * g x)
    ≤ Σcube (λ x → f x * f x) * Σcube (λ x → g x * g x)
cube-cauchy-schwarz {n} f g =
  subst₂ _≤_ (cong₂ _*_ (bridge (λ x → f x * g x)) (bridge (λ x → f x * g x)))
             (cong₂ _*_ (bridge (λ x → f x * f x)) (bridge (λ x → g x * g x)))
             (cauchy-schwarz {2 ^ n} (λ i → f (dec i)) (λ i → g (dec i)))

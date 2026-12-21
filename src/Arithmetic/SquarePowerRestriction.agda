{-# OPTIONS --safe --without-K #-}
-- Power restriction for one five-leg square.
--
-- The source and target each have five legs. ListMapDegeneration.restrict
-- then uses (1 + k · 6n²)⁴ shared copies of the k-th power. The entrywise
-- Lead hypothesis is an argument: the coefficient agreement supplied to
-- SquareLeadingAction. The five-leg action identity remains a hypothesis.
-- The alphabet is the one fixed by the leg dimensions.
--
-- Eto, Theorem 7.8, the copy count before the price bound.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquarePowerRestriction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (commutativeSemiring)
open import Data.List.Base using (_∷_; [])
open import Data.Nat.Base using (ℕ; _*_; _^_; suc)
open import Polynomial.ListRing R using (polyRing)
import Tensor.Coefficients as Coefficients
open import Tensor.Restriction commutativeSemiring using (Restricts)
open import Tensor.Legwise using (module Ops)
open import Arithmetic.CopyRestriction commutativeSemiring using (⟨_⟩⊗_)
open import Arithmetic.ListMapDegeneration R using (laws; restrict)

private
  RS = commutativeSemiring
  PS = CommutativeRing.commutativeSemiring polyRing

open import Tensor.Finite RS using (Tensor)
import Tensor.Finite PS as F
open Ops RS using (power)
open Coefficients.Laws {R = RS} {P = PS} laws using (C)
open Coefficients.Leading RS PS laws using (Lead)

cutoff : ℕ → ℕ
cutoff n = 6 * n * n

-- Five source legs and five target legs. The copy exponent is the tail length.
module Five (n : ℕ) {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
            (As : F.Maps (e₀ ∷ e₁ ∷ e₂ ∷ e₃ ∷ e₄ ∷ []) (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ d₄ ∷ []))
            (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ d₄ ∷ []))
            (U : Tensor (e₀ ∷ e₁ ∷ e₂ ∷ e₃ ∷ e₄ ∷ []))
            (action : ∀ i → Lead (cutoff n)
              (F.act As (λ z → C (T z)) i) (U i)) where

  restricted : ∀ k →
    Restricts (⟨ suc (k * cutoff n) ^ 4 ⟩⊗ power T k) (power U k)
  restricted k = restrict As T U action k

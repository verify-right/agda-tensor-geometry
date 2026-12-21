{-# OPTIONS --safe --without-K #-}
-- Additive price of one five-leg square at a fixed cutoff.
--
-- SquarePowerRestriction.Five.restricted realises the kth power of the
-- target as a restriction of (1 + k·6n²)⁴ copies of the kth power of the
-- source. The entrywise Lead (6n²) hypothesis remains an argument.
-- A nonzero entry of the target, together with the absence of zero
-- divisors, supplies a nonzero entry of every positive power.
-- PreflatDegeneration.Prices.monotone then bounds the target price by the
-- source price. The shared copy charge is removed by that positive-power
-- comparison. No normalized price and no sum law are used.
--
-- The alphabet is the leg dimensions of this square.
-- SquareFixedLoss.fixed-loss remains the later step: replace that alphabet
-- by a power and remove the four-wire charge.
--
-- Eto, Theorem 7.8, the fixed-alphabet price comparison.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing; CommutativeSemiring)
module Arithmetic.SquarePreflatBound {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {r ℓ} (R : CommutativeRing r ℓ) where

open import Data.List.Base using (_∷_; []; length)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (¬_)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
import Polynomial.ListRing R as Poly
open Poly using (polyRing; const; coeff; _*ₚ_; _≈ₚ_; ≈-refl; coeffs)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.ListMapDegeneration R using (laws)
import Arithmetic.SquarePowerRestriction R as Square
open Square using (cutoff)

private
  K = CommutativeRing.commutativeSemiring R
  P = CommutativeRing.commutativeSemiring polyRing
  module RK = CommutativeSemiring K

import Tensor.Coefficients as Coefficients
open Coefficients.Laws {R = K} {P = P} laws using (C; constant)
open Coefficients.Leading K P laws using (Lead)
open import Tensor.Finite K using (Tensor; Index)
import Tensor.Finite P as F
open import Tensor.Restriction K using (Restricts)
open import Tensor.Zero K using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops K using (power)
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)
import Arithmetic.NonzeroTensorPower K as NZ

one : C RK.1# ≈ₚ CommutativeSemiring.1# P
one = ≈-refl

mul : ∀ a b → C (a RK.* b) ≈ₚ (C a *ₚ C b)
mul a b = coeffs proof
  where
  proof : ∀ n → coeff (const (a RK.* b)) n RK.≈ coeff (const a *ₚ const b) n
  proof zero = RK.sym (constant a (const b) zero)
  proof (suc i) = RK.sym (RK.trans (constant a (const b) (suc i)) (RK.zeroʳ a))

import Arithmetic.PreflatDegeneration M _≤_ ≤-reflexive ≤-trans ∙-mono
  K P laws one mul as PD

module Prices
  (arch : Archimedean)
  (charge : ℕ → Carrier)
  (group : Grouping charge)
  (floor : ε ≤ charge 0)
  (price : ∀ {ds} → Tensor ds → Carrier)
  (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
     Restricts S T → ¬ IsZero T → price T ≤ price S)
  (lower : ∀ {ds} (T : Tensor ds) k → ¬ IsZero (power T (suc k)) →
     (suc k × price T) ≤ price (power T (suc k)))
  (upper : ∀ {ds} (T : Tensor ds) k →
     price (power T (suc k)) ≤ (suc k × price T))
  (shared : ∀ {e es} (T : Tensor (e ∷ es)) n →
     price (⟨ (suc n) ^ length es ⟩⊗ T) ≤ (price T ∙ charge (B (length es) n)))
  where

  open PD.Prices arch charge group floor price kept lower upper shared
    using (monotone)

  module Five (n : ℕ) {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
              (As : F.Maps (e₀ ∷ e₁ ∷ e₂ ∷ e₃ ∷ e₄ ∷ [])
                           (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ d₄ ∷ []))
              (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ d₄ ∷ []))
              (U : Tensor (e₀ ∷ e₁ ∷ e₂ ∷ e₃ ∷ e₄ ∷ []))
              (action : ∀ i → Lead (cutoff n)
                (F.act As (λ z → C (T z)) i) (U i))
              (split : ∀ x y → x RK.* y RK.≈ RK.0# →
                (x RK.≈ RK.0#) ⊎ (y RK.≈ RK.0#))
              (entry : Index (e₀ ∷ e₁ ∷ e₂ ∷ e₃ ∷ e₄ ∷ []))
              (nz : ¬ (U entry RK.≈ RK.0#)) where

    private module Pow = NZ.Powers split

    alive : ∀ k → ¬ IsZero (power U (suc k))
    alive k = Pow.present (Pow.powered U entry nz k)

    route : ∀ k →
      Restricts (⟨ suc (k * cutoff n) ^ 4 ⟩⊗ power T k) (power U k)
    route k = Square.Five.restricted n As T U action k

    compared : price U ≤ price T
    compared = monotone As T U action alive

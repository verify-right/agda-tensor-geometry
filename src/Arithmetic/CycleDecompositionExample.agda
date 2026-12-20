{-# OPTIONS --safe --without-K #-}
-- The permutation σ = (0 1 2)(3 4) of Fin 5, with global period 6.
--   u = (2, −5, 3, 1, −1): both cycle sums vanish; the base points are 0 and 3, and summing u forward to them
--       gives the fixed point x = (0, −2, 3, 0, −1).
--   u = (1, 0, 0, 0, 0): the first cycle sum is 1, so W 6 0 = 2 (two laps), the cycle average is 1/3
--       (3 · W 6 0 = 6 · W 3 0), and the orbit of 0 under α is unbounded in coordinate 0.
module Arithmetic.CycleDecompositionExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _*_; 0ℤ)
open import Data.Product.Base using (∃; _,_)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)
open import Arithmetic.CycleDecomposition using (module Fixed-points; module Permutation)

σ : Fin 5 → Fin 5
σ zero = suc zero
σ (suc zero) = suc (suc zero)
σ (suc (suc zero)) = zero
σ (suc (suc (suc zero))) = suc (suc (suc (suc zero)))
σ (suc (suc (suc (suc zero)))) = suc (suc (suc zero))

σ⁻¹ : Fin 5 → Fin 5
σ⁻¹ zero = suc (suc zero)
σ⁻¹ (suc zero) = zero
σ⁻¹ (suc (suc zero)) = suc zero
σ⁻¹ (suc (suc (suc zero))) = suc (suc (suc (suc zero)))
σ⁻¹ (suc (suc (suc (suc zero)))) = suc (suc (suc zero))

σ⁻¹σ : ∀ i → σ⁻¹ (σ i) ≡ i
σ⁻¹σ zero = refl
σ⁻¹σ (suc zero) = refl
σ⁻¹σ (suc (suc zero)) = refl
σ⁻¹σ (suc (suc (suc zero))) = refl
σ⁻¹σ (suc (suc (suc (suc zero)))) = refl

σ-inj : ∀ {i j} → σ i ≡ σ j → i ≡ j
σ-inj {i} {j} e = PE.trans (PE.sym (σ⁻¹σ i)) (PE.trans (PE.cong σ⁻¹ e) (σ⁻¹σ j))

module Balanced-case where
  u : Fin 5 → ℤ
  u zero = + 2
  u (suc zero) = - (+ 5)
  u (suc (suc zero)) = + 3
  u (suc (suc (suc zero))) = + 1
  u (suc (suc (suc (suc zero)))) = - (+ 1)

  -- Without computing a period, the general theorem applies to any injective σ.
  open Permutation σ σ-inj u using () renaming (fixed-point⇔ to fixed-point⇔-any)

  -- With the explicit global period 6 everything evaluates.
  open Fixed-points σ 5 (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl
                           ; (suc (suc (suc zero))) → refl ; (suc (suc (suc (suc zero)))) → refl }) u

  vanish : CycleSumsVanish
  vanish zero = refl
  vanish (suc zero) = refl
  vanish (suc (suc zero)) = refl
  vanish (suc (suc (suc zero))) = refl
  vanish (suc (suc (suc (suc zero)))) = refl

  x : Fin 5 → ℤ
  x i = W (t i) i

  fixed : Fixed x
  fixed = solution vanish

  x₀ : x zero ≡ + 0
  x₀ = refl
  x₁ : x (suc zero) ≡ - (+ 2)
  x₁ = refl
  x₂ : x (suc (suc zero)) ≡ + 3
  x₂ = refl
  x₃ : x (suc (suc (suc zero))) ≡ + 0
  x₃ = refl
  x₄ : x (suc (suc (suc (suc zero)))) ≡ - (+ 1)
  x₄ = refl

  -- Base points: 0 for the 3-cycle and 3 for the 2-cycle.
  base₂ : base (suc (suc zero)) ≡ zero
  base₂ = refl
  base₄ : base (suc (suc (suc (suc zero)))) ≡ suc (suc (suc zero))
  base₄ = refl

  exists : ∃ λ y → Fixed y
  exists = Equivalence.from fixed-point⇔ vanish

module Drifting-case where
  u : Fin 5 → ℤ
  u zero = + 1
  u _ = 0ℤ

  open Fixed-points σ 5 (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl
                           ; (suc (suc (suc zero))) → refl ; (suc (suc (suc (suc zero)))) → refl }) u

  two-laps : W 6 zero ≡ + 2
  two-laps = refl

  -- The cycle of 0 has length 3 and sum 1: average 1/3.
  average-one-third : + 3 * W 6 zero ≡ + 6 * W 3 zero
  average-one-third = newton-average 3 zero refl

  no-fixed-point : ¬ (∃ λ y → Fixed y)
  no-fixed-point h with Equivalence.to fixed-point⇔ h zero
  ... | ()

  unbounded : ¬ Bounded (λ _ → 0ℤ) zero
  unbounded b with Equivalence.to (orbit-bounded⇔ (λ _ → 0ℤ) zero) b
  ... | ()

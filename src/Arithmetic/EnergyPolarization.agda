{-# OPTIONS --safe --without-K #-}
-- Polarization identity for the energy (squared Frobenius norm) of
-- integer matrices of the same shape:
--
--     energy (X - Y) + 2 · tr (X · Yᵀ) = energy X + energy Y.
--
-- Here tr (X · Yᵀ) = Σᵢ Σₗ X i l · Y i l is the Frobenius inner product
-- ⟨X, Y⟩, so this is the matrix form of ‖x − y‖² + 2⟨x, y⟩ = ‖x‖² + ‖y‖²
-- (the law of cosines). It holds entry by entry, (x − y)² + 2xy = x² + y²,
-- and the finite double sum is additive and commutes with multiplication
-- by 2.
--
-- `energy` and `tr` are not redefined here. They are
-- `Matrix.Frobenius.energy` and `Matrix.Trace.tr`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda),
-- instantiated at the integers exactly as in `Arithmetic.EnergyScale`.
-- Additivity of `sum` is `∑-distrib-+` from the standard library's
-- `Algebra.Properties.CommutativeMonoid.Sum`.
-- Mathlib counterpart (inner product spaces): `norm_sub_sq_real`
-- (Mathlib/Analysis/InnerProductSpace/Basic.lean).
module Arithmetic.EnergyPolarization where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R
  using (Matrix; _·_; _ᵀ; tr; sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Frobenius R using (energy)
open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring R)
  using (∑-distrib-+)
open ≡-Reasoning

-- Entrywise difference of two integer matrices of the same shape, as in
-- the residuals of `Integer.TwoError`.
infixl 6 _-ᴹ_
_-ᴹ_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(X -ᴹ Y) i j = X i j - Y i j

private
  -- The double sum Σᵢ Σⱼ over an m×n index set.
  Σ² : ∀ {m n} → Matrix m n → ℤ
  Σ² {m} {n} f = sum {m} (λ i → sum {n} (λ j → f i j))

  Σ²-+ : ∀ {m n} (f g : Matrix m n) →
    Σ² (λ i j → f i j + g i j) ≡ Σ² f + Σ² g
  Σ²-+ {m} {n} f g = begin
    Σ² (λ i j → f i j + g i j)
      ≡⟨ sum-cong-≋ {m} (λ i → ∑-distrib-+ {n} (f i) (g i)) ⟩
    sum {m} (λ i → sum {n} (f i) + sum {n} (g i))
      ≡⟨ ∑-distrib-+ {m} (λ i → sum {n} (f i)) (λ i → sum {n} (g i)) ⟩
    Σ² f + Σ² g
      ∎

  Σ²-* : ∀ {m n} (c : ℤ) (f : Matrix m n) → c * Σ² f ≡ Σ² (λ i j → c * f i j)
  Σ²-* {m} {n} c f = begin
    c * Σ² f
      ≡⟨ *-distribˡ-sum {m} c (λ i → sum {n} (f i)) ⟩
    sum {m} (λ i → c * sum {n} (f i))
      ≡⟨ sum-cong-≋ {m} (λ i → *-distribˡ-sum {n} c (f i)) ⟩
    Σ² (λ i j → c * f i j)
      ∎

  -- (x − y)² + 2xy = x² + y², a commutative ring identity.
  polarize : ∀ x y → (x - y) * (x - y) + + 2 * (x * y) ≡ x * x + y * y
  polarize = solve-∀

-- energy (X − Y) + 2·tr (X·Yᵀ) = energy X + energy Y. Both energies and
-- the trace unfold definitionally to double sums of entrywise products,
-- so the proof is `polarize` under the double sum, combined by `Σ²-+`
-- and `Σ²-*`.
energy-polarization : ∀ {m n} (X Y : Matrix m n) →
  energy (X -ᴹ Y) + + 2 * tr (X · Y ᵀ) ≡ energy X + energy Y
energy-polarization {m} {n} X Y = begin
  energy (X -ᴹ Y) + + 2 * tr (X · Y ᵀ)
    ≡⟨⟩
  Σ² (λ i j → (X i j - Y i j) * (X i j - Y i j)) + + 2 * Σ² (λ i j → X i j * Y i j)
    ≡⟨ cong (λ s → Σ² (λ i j → (X i j - Y i j) * (X i j - Y i j)) + s)
         (Σ²-* (+ 2) (λ i j → X i j * Y i j)) ⟩
  Σ² (λ i j → (X i j - Y i j) * (X i j - Y i j)) + Σ² (λ i j → + 2 * (X i j * Y i j))
    ≡⟨ sym (Σ²-+ (λ i j → (X i j - Y i j) * (X i j - Y i j))
                 (λ i j → + 2 * (X i j * Y i j))) ⟩
  Σ² (λ i j → (X i j - Y i j) * (X i j - Y i j) + + 2 * (X i j * Y i j))
    ≡⟨ sum-cong-≋ {m} (λ i → sum-cong-≋ {n} (λ j → polarize (X i j) (Y i j))) ⟩
  Σ² (λ i j → X i j * X i j + Y i j * Y i j)
    ≡⟨ Σ²-+ (λ i j → X i j * X i j) (λ i j → Y i j * Y i j) ⟩
  energy X + energy Y
    ∎

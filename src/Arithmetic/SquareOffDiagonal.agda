{-# OPTIONS --safe --without-K #-}
-- Vanishing of a square-wire supply entry off either diagonal.
--
-- SquareWireSupply.supply-entry multiplies SquareStar.centre by four wire
-- deltas. The centre is zero when the first labels of either opposite pair
-- differ, by SquareStar.I-off, so the supply entry is zero. An arbitrary
-- coefficient — the centre weight, or the vertex monomials of
-- SquareMonomials — multiplies that zero on the left and remains zero.
-- The argument does not inspect the coefficient and does not use a
-- Vandermonde inverse.
--
-- Eto, Theorem 7.8, the off-diagonal terms of the polynomial action.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquareOffDiagonal {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; 0#; refl; trans; *-cong; zeroˡ; zeroʳ)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Matrix.Base R using (Matrix)
open import Arithmetic.SquareStar R using (centre; I-off)
open import Arithmetic.SquareWireSupply R using (supply-entry)

centre-off-left : ∀ {q} (C : Matrix q q) {h h′ : Fin q} → h ≢ h′ → (k k′ : Fin q) →
  centre C h h′ k k′ ≈ 0#
centre-off-left C ne k k′ =
  trans (*-cong (I-off ne) refl) (zeroˡ _)

centre-off-right : ∀ {q} (C : Matrix q q) (h h′ : Fin q) {k k′ : Fin q} → k ≢ k′ →
  centre C h h′ k k′ ≈ 0#
centre-off-right C h h′ ne =
  trans (*-cong refl (trans (*-cong (I-off ne) refl) (zeroˡ _))) (zeroʳ _)

supply-off-left : ∀ {q L} (C : Matrix q q) {h h′ : Fin q} → h ≢ h′ →
  (k k′ : Fin q) (ℓ ℓ′ m m′ ℓ₀ m₀ : Fin L) →
  supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ ≈ 0#
supply-off-left C h≢ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ =
  trans (*-cong (centre-off-left C h≢ k k′) refl) (zeroˡ _)

supply-off-right : ∀ {q L} (C : Matrix q q) (h h′ : Fin q) {k k′ : Fin q} → k ≢ k′ →
  (ℓ ℓ′ m m′ ℓ₀ m₀ : Fin L) →
  supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ ≈ 0#
supply-off-right C h h′ k≢ ℓ ℓ′ m m′ ℓ₀ m₀ =
  trans (*-cong (centre-off-right C h h′ k≢) refl) (zeroˡ _)

-- γ stands for any product of vertex monomials and a centre coefficient.
action-off : ∀ {q L} (C : Matrix q q) {h h′ k k′ : Fin q}
  (ℓ ℓ′ m m′ ℓ₀ m₀ : Fin L) → h ≢ h′ ⊎ k ≢ k′ →
  ∀ γ → γ * supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ ≈ 0#
action-off C {k = k} {k′ = k′} ℓ ℓ′ m m′ ℓ₀ m₀ (inj₁ h≢) γ =
  trans (*-cong refl (supply-off-left C h≢ k k′ ℓ ℓ′ m m′ ℓ₀ m₀)) (zeroʳ γ)
action-off C {h = h} {h′ = h′} ℓ ℓ′ m m′ ℓ₀ m₀ (inj₂ k≢) γ =
  trans (*-cong refl (supply-off-right C h h′ k≢ ℓ ℓ′ m m′ ℓ₀ m₀)) (zeroʳ γ)

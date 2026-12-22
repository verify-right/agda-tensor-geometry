{-# OPTIONS --safe --without-K #-}
-- Vanishing of a square-wire supply entry when a vertex node pair differs.
--
-- SquareWireSupply.supply-entry multiplies SquareStar.centre by
-- (I ℓ ℓ₀ * I ℓ′ ℓ₀) * (I m m₀ * I m′ m₀). If ℓ ≢ ℓ′, then for every
-- centre index c the product I ℓ c * I ℓ′ c is 0#: ℓ and ℓ′ cannot both
-- equal c, because equality is transitive, so one factor is off the
-- diagonal and SquareStar.I-off sends it to 0#. The same holds for m ≢ m′
-- at every centre index m₀. A zero factor makes the supply entry 0#. The
-- centre coefficient and the primary labels stay arbitrary.
--
-- This is the node-index half of the vanishing used in
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8
-- ("The values of T_C"), https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- Primary-label vanishing remains SquareOffDiagonal.
open import Algebra.Bundles using (Semiring)
module Arithmetic.SquareSupplyNodeOff {c ℓ} (R : Semiring c ℓ) where

open Semiring R using (Carrier; _≈_; _*_; 0#; refl; trans; *-cong; zeroˡ; zeroʳ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym) renaming (trans to ≡-trans)
open import Matrix.Base R using (Matrix; I)
open import Arithmetic.SquareStar R using (I-off)
open import Arithmetic.SquareWireSupply R using (supply-entry)

-- The two node indices cannot both meet the same centre index.
node-pair-off : ∀ {L} {ℓ ℓ′ : Fin L} → ℓ ≢ ℓ′ → (c : Fin L) → I ℓ c * I ℓ′ c ≈ 0#
node-pair-off {ℓ = ℓ} {ℓ′} ne c = at-centre (ℓ ≟ c)
  where
  at-centre : Dec (ℓ ≡ c) → I ℓ c * I ℓ′ c ≈ 0#
  at-centre (yes ℓ≡c) =
    trans (*-cong refl (I-off (λ ℓ′≡c → ne (≡-trans ℓ≡c (sym ℓ′≡c))))) (zeroʳ _)
  at-centre (no ℓ≢c) =
    trans (*-cong (I-off ℓ≢c) refl) (zeroˡ _)

supply-node-off-left : ∀ {q L} (C : Matrix q q) (h h′ k k′ : Fin q) {ℓ ℓ′ : Fin L} →
  ℓ ≢ ℓ′ → (m m′ ℓ₀ m₀ : Fin L) →
  supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ ≈ 0#
supply-node-off-left C h h′ k k′ ℓ≢ m m′ ℓ₀ m₀ =
  trans (*-cong refl (trans (*-cong (node-pair-off ℓ≢ ℓ₀) refl) (zeroˡ _))) (zeroʳ _)

supply-node-off-right : ∀ {q L} (C : Matrix q q) (h h′ k k′ : Fin q) (ℓ ℓ′ : Fin L)
  {m m′ : Fin L} → m ≢ m′ → (ℓ₀ m₀ : Fin L) →
  supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ ≈ 0#
supply-node-off-right C h h′ k k′ ℓ ℓ′ m≢ ℓ₀ m₀ =
  trans (*-cong refl (trans (*-cong refl (node-pair-off m≢ m₀)) (zeroʳ _))) (zeroʳ _)

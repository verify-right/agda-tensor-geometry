{-# OPTIONS --safe --without-K #-}
-- A product of independent finite sums.
--
-- Σᵢ Σⱼ fᵢ gⱼ = (Σᵢ fᵢ)(Σⱼ gⱼ). The identity is the semiring distributivity
-- law already recorded as Matrix.Kronecker.sum-product. The two diagonal
-- filters of SquareFilterPair are the sums of
--   N(2n, j) · uⱼ^P
-- over the same node list, with P the filter power of each diagonal. Their
-- joint value is therefore the double sum of the separated factors.
--
-- Eto, Theorem 7.8, the paired diagonal filters.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
module Arithmetic.SquareFilterSum where

module Product {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R
  open import Data.Fin.Base using (Fin)
  open import Data.Nat.Base using (ℕ)
  open import Matrix.Base semiring using (sum)
  open import Matrix.Kronecker R using (sum-product)

  -- Summing a product of separate factors is the product of the sums.
  separate : ∀ {m n} (f : Fin m → Carrier) (g : Fin n → Carrier) →
    sum {m} (λ i → sum {n} (λ j → f i * g j)) ≈ sum f * sum g
  separate f g = sym (sum-product f g)

module Diagonals {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R renaming (_*_ to _·_; sym to ≈-sym)
  open import Data.Nat.Base using (ℕ; _*_; _<_; _≤_)
  open import Data.List.Base using (List; length; lookup)
  open import Data.Fin.Base using (Fin; toℕ)
  open import Relation.Binary.PropositionalEquality using (_≡_)
  open import Matrix.Base semiring using (sum)
  open import Matrix.Kronecker commutativeSemiring using (sum-product)
  open import Polynomial.UnitNodeVanishing R using (Sep)
  open import Arithmetic.VandermondeInverse R using (pw; N)
  open import Arithmetic.SquareFilterExponent using (filter-power)
  open import Arithmetic.SquareFilterPair using (module Pair)
  open Pair R

  module Nodes (as : List Carrier) (sep : Sep as) (n : ℕ)
              (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 * n)
              (nodes : 4 * n < length as) where
    open Both as sep n centre centre≡ nodes using (paired)

    -- The two diagonal summands. Each is the summand of filtered-sum.
    factorˡ : ℕ → ℕ → ℕ → ℕ → Fin (length as) → Carrier
    factorˡ h v₁ v₂ g j =
      N as sep centre j · pw (lookup as j) (filter-power n h v₁ v₂ g)

    factorʳ : ℕ → ℕ → ℕ → ℕ → Fin (length as) → Carrier
    factorʳ k u₁ u₂ g′ j =
      N as sep centre j · pw (lookup as j) (filter-power n k u₁ u₂ g′)

    -- The product of the two filtered sums is the double sum of the factors.
    separated : ∀ h v₁ v₂ g k u₁ u₂ g′ →
      sum {length as} (λ i → sum {length as} (λ j → factorˡ h v₁ v₂ g i · factorʳ k u₁ u₂ g′ j))
        ≈ paired h v₁ v₂ g k u₁ u₂ g′
    separated h v₁ v₂ g k u₁ u₂ g′ =
      ≈-sym (sum-product (factorˡ h v₁ v₂ g) (factorʳ k u₁ u₂ g′))

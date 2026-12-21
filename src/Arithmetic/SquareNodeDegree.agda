{-# OPTIONS --safe --without-K #-}
-- ε-degree of one square node in Eto, Theorem 7.8.
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.3, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- The vertex powers of ε are the exponents in `SquareMonomials.Diagonal`
-- and the same shapes in `Diagonal′`:
--   a  : 2hv₁
--   a′ : 3n² ∸ (h² + 2hv₂)
--   b  : 2ku₁
--   b′ : 3n² ∸ (k² + 2ku₂).
-- `SquareCentrePolynomial.Centre.deg` adds the natural squares
-- toℕ g ^ 2 + toℕ g′ ^ 2. `square-exponent` adds the two
-- `diagonal-exponent`s. Each of those is one pair of vertex exponents
-- plus a product g·g or g′·g′, with these same truncated subtractions.
--
-- The four vertex exponents plus the two squares equal `square-exponent`.
-- The natural power x ^ 2 reduces to x·(x·1), hence to the product x·x
-- already used by `diagonal-exponent`. The exactness hypotheses of
-- `square-exponent-identity` are not required: both sides truncate in
-- the same place. Under h² + 2hv₂ ≤ 3n², k² + 2ku₂ ≤ 3n²,
-- g + v₁ ≡ h + v₂ and g′ + u₁ ≡ k + u₂, that identity rewrites the
-- common value as 6n² + (g − h)² + (g′ − k)². This identifies
-- exponents. It is not the five-leg action.
module Arithmetic.SquareNodeDegree where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _^_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂; module ≡-Reasoning)

open import Arithmetic.SquareFilterExponent using (square-exponent)

------------------------------------------------------------------------
-- The four vertex ε-exponents.

-- a-entry at output label v₁.
a-exponent : ℕ → ℕ → ℕ
a-exponent h v₁ = 2 * h * v₁

-- a′-entry at output label v₂. The subtraction is the one in `Diagonal.a′-entry`.
a′-exponent : ℕ → ℕ → ℕ → ℕ
a′-exponent n h v₂ = 3 * n * n ∸ (h * h + 2 * h * v₂)

-- b and b′ use the same exponents at labels k, u₁, u₂.
b-exponent : ℕ → ℕ → ℕ
b-exponent = a-exponent

b′-exponent : ℕ → ℕ → ℕ → ℕ
b′-exponent = a′-exponent

-- The four vertex exponents and the two natural squares.
node-exponent : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
node-exponent n h v₁ v₂ g k u₁ u₂ g′ =
  a-exponent h v₁ + a′-exponent n h v₂ + b-exponent k u₁ + b′-exponent n k u₂ + (g ^ 2 + g′ ^ 2)

------------------------------------------------------------------------
-- The sum equals `square-exponent`.

private
  -- x ^ 2 = x · (x · 1).
  square : ∀ x → x ^ 2 ≡ x * x
  square x = cong (x *_) (NP.*-identityʳ x)

  squares : ∀ g g′ → g ^ 2 + g′ ^ 2 ≡ g * g + g′ * g′
  squares g g′ = cong₂ _+_ (square g) (square g′)

  -- Pass z through y.
  swap : ∀ x y z → x + y + z ≡ x + z + y
  swap x y z =
    trans (NP.+-assoc x y z)
      (trans (cong (x +_) (NP.+-comm y z)) (sym (NP.+-assoc x z y)))

  -- The centre sum g·g + g′·g′ splits across the two diagonals.
  regroup : ∀ a a′ b b′ g g′ →
    a + a′ + b + b′ + (g + g′) ≡ (a + a′ + g) + (b + b′ + g′)
  regroup a a′ b b′ g g′ = begin
    a + a′ + b + b′ + (g + g′)    ≡⟨ sym (NP.+-assoc (a + a′ + b + b′) g g′) ⟩
    a + a′ + b + b′ + g + g′      ≡⟨ cong (_+ g′) (swap (a + a′ + b) b′ g) ⟩
    a + a′ + b + g + b′ + g′      ≡⟨ cong (λ t → t + b′ + g′) (swap (a + a′) b g) ⟩
    a + a′ + g + b + b′ + g′      ≡⟨ cong (_+ g′) (NP.+-assoc (a + a′ + g) b b′) ⟩
    a + a′ + g + (b + b′) + g′    ≡⟨ NP.+-assoc (a + a′ + g) (b + b′) g′ ⟩
    (a + a′ + g) + (b + b′ + g′)  ∎
    where open ≡-Reasoning

node-exponent≡ : ∀ n h v₁ v₂ g k u₁ u₂ g′ →
  node-exponent n h v₁ v₂ g k u₁ u₂ g′ ≡ square-exponent n h v₁ v₂ g k u₁ u₂ g′
node-exponent≡ n h v₁ v₂ g k u₁ u₂ g′ =
  trans (cong (λ s → a-exponent h v₁ + a′-exponent n h v₂ + b-exponent k u₁ + b′-exponent n k u₂ + s)
              (squares g g′))
        (regroup (a-exponent h v₁) (a′-exponent n h v₂) (b-exponent k u₁) (b′-exponent n k u₂)
                 (g * g) (g′ * g′))

------------------------------------------------------------------------
-- The same identity with `Centre.deg` in place of the two natural squares.

module WithDegree {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R using (Carrier)
  open import Data.Product.Base using (_×_)
  open import Data.Fin.Base using (Fin; toℕ)
  open import Arithmetic.SquareWeights R using (Weight)
  open import Arithmetic.SquareCentrePolynomial R using (module Centre)

  module _ {q : ℕ} (w : Weight (Fin q × Fin q)) (x y : Carrier) where
    open Centre w x y using (deg)

    -- `deg g g′` is toℕ g ^ 2 + toℕ g′ ^ 2, so `node-exponent≡` applies.
    degree≡ : ∀ n h v₁ v₂ k u₁ u₂ (g g′ : Fin q) →
      a-exponent h v₁ + a′-exponent n h v₂ + b-exponent k u₁ + b′-exponent n k u₂ + deg g g′
        ≡ square-exponent n h v₁ v₂ (toℕ g) k u₁ u₂ (toℕ g′)
    degree≡ n h v₁ v₂ k u₁ u₂ g g′ =
      node-exponent≡ n h v₁ v₂ (toℕ g) k u₁ u₂ (toℕ g′)

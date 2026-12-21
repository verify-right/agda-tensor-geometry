{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 7.8, p. 34.
-- https://hexagonmath.org/pdf/2612.04265v1#page=34
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.SquareAlphabetPrice {c e o}
  (commutativeMonoid : CommutativeMonoid c e)
  (let open CommutativeMonoid commutativeMonoid)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Algebra.Properties.CommutativeMonoid.Mult commutativeMonoid
  using (_×_; ×-distrib-+)
open import Data.Nat.Base using (ℕ; >-nonZero; suc; _∸_; _*_; _^_)
  renaming (_≤_ to _≤ⁿ_)
import Data.Nat.Properties as N
open import Arithmetic.LinearOverhead commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.SquareFixedLoss commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (module Wires)
open import Algebra.Bundles using (CommutativeSemiring)

-- L n is the total cost of four wires on n + 1 letters.
-- The output has twice this value. Only a lower bound on its growth is needed.
module Cost (L : ℕ → Carrier) (group : Grouping L)
  (mono : ∀ {i j} → i ≤ⁿ j → L i ≤ L j)
  (arch : Archimedean)
  (cancel : ∀ {a b d} → (a ∙ d) ≤ (b ∙ d) → a ≤ b) where

  open Wires L group using (fixed-loss)

  wire : ℕ → Carrier
  wire q = L (q ∸ 1)

  lower : ∀ q p →
    (∀ i → (suc i × wire q) ≤ wire (q ^ suc i)) →
    (∀ i → let r = q ^ suc i in
      (wire r ∙ wire r) ≤ ((suc i × p) ∙ wire (4 * r ∸ 3))) →
    wire q ≤ p
  lower q p growth comparison = cancel (fixed-loss arch q (wire q ∙ wire q) p step)
    where
    step : ∀ i → (suc i × (wire q ∙ wire q)) ≤ ((suc i × p) ∙ wire (4 * (q ^ suc i)))
    step i = ≤-trans (≤-reflexive (×-distrib-+ (wire q) (wire q) (suc i)))
      (≤-trans (∙-mono (growth i) (growth i))
        (≤-trans (comparison i) (∙-mono (≤-reflexive refl)
          (mono (N.∸-monoˡ-≤ 1 (N.m∸n≤m (4 * (q ^ suc i)) 3))))))

  module Squares {a b} (R : CommutativeSemiring a b) where
    open import Arithmetic.SquareAlphabet R using (square; square-power; weights; units)
    open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix)
    open import Tensor.Finite R using (Tensor; _≈ᵗ_)
    open import Tensor.Legwise using (module Ops)
    open Ops R using (power)
    private module K = CommutativeSemiring R

    -- The comparison at one alphabet is where the five-site argument enters.
    lift : (P : ∀ {ds} → Tensor ds → Carrier) →
      (∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → P S ≤ P T) →
      (∀ {ds} (T : Tensor ds) i → P (power T (suc i)) ≤ (suc i × P T)) →
      (∀ {r} → 1 ≤ⁿ r → (A B : Matrix r r) → (∀ i j → A i j K.* B i j K.≈ K.1#) →
        (wire r ∙ wire r) ≤ (P (square A) ∙ wire (4 * r ∸ 3))) →
      ∀ {q} → 1 ≤ⁿ q → (C D : Matrix q q) → (∀ i j → C i j K.* D i j K.≈ K.1#) →
      (∀ i → (suc i × wire q) ≤ wire (q ^ suc i)) → wire q ≤ P (square C)
    lift P respect upper compare {q} positive C D inv growth =
      lower q (P (square C)) growth λ i →
        ≤-trans (compare (N.m^n>0 q {{>-nonZero positive}} (suc i)) (weights C (suc i)) (weights D (suc i)) (units C D inv (suc i)))
          (∙-mono (≤-trans (respect (square-power C (suc i))) (upper (square C) i))
            (≤-reflexive refl))

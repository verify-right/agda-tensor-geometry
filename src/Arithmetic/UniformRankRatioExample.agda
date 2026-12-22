{-# OPTIONS --safe --without-K #-}
-- Numerical instances of Arithmetic.UniformRankRatio, and the empty-list case
-- of its two budget statements for an arbitrary Smith certificate.
module Arithmetic.UniformRankRatioExample where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.List.Base using (List; [])
open import Data.List.Relation.Unary.All using () renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Unique.Propositional using () renaming ([] to []ᵁ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ℤP
private
  Zring = ℤP.+-*-commutativeRing
open import Matrix.Base (CommutativeRing.semiring Zring) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Zring) using (power)
open import Integer.Smith using (Result)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.UniformRankRatio

-- ρ = 1 of R = 4 is the ratio 1/4 ≤ 1/3 (a = 1, b = 3); D = 3, h = 1 gives
-- D · ρ = 3 ≤ h · R = 4.
ratio-instance : 3 * 1 ≤ 1 * 4
ratio-instance = uniform-ratio-deficit 3 1 1 3 1 4 (s≤s z≤n) (s≤s (s≤s (s≤s z≤n))) (s≤s (s≤s (s≤s z≤n)))

-- ρ = 3 < R = 4: D = 4, h = 3.
gap-instance : 4 * 3 ≤ (4 ∸ 1) * 4
gap-instance = uniform-ratio-deficit 4 3 3 4 3 4 (s≤s z≤n)
  (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))) 
  (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)
  module _ (r≥1 : 1 ≤ r) (sk : Result (power 3 X)) where
    empty-uniform = rank-loss-uniform s r≥1 2 sk {[]} (λ _ → 0) (λ _ → 0) 2 1 1 2
      (s≤s z≤n) (s≤s (s≤s z≤n)) []ᴬ []ᵁ []ᴬ []ᴬ
    empty-gap = rank-loss-strict-gap s r≥1 2 sk {[]} (λ _ → 0) (λ _ → 0) []ᴬ []ᵁ []ᴬ []ᴬ

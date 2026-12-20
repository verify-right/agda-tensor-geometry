{-# OPTIONS --safe --without-K #-}
-- `retained-dimension-projector` on a 2×2 instance, and a
-- counterexample showing that the premise d ≠ 0 cannot be dropped.
module Arithmetic.RetainedDimensionExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Integer.Base using (+_; _+_; _*_; _≤_; +≤+)
import Data.Integer.Properties as Z
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation using (¬_)
open import Arithmetic.RetainedDimension using (retained-dimension-projector)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix; _·_; _ᵀ; tr)
open import Matrix.Frobenius R using (energy)

-- d = 2, r = 2. B = I₂ − E₀ with E₀ = diag(1, 0) has rank s = 1 and
-- kernel dimension k = 1. The scaled residual E = 2E₀ = diag(2, 0)
-- equals the scaled kernel projector K = 2·diag(1, 0).
K : Matrix 2 2
K zero zero = + 2
K _ _ = + 0

energy-K : energy K ≡ + 4
energy-K = refl

-- Retention premises, by evaluation: (KKᵀ)ᵢᵢ = 2Kᵢᵢ and tr K = 2·1.
diagonal : ∀ i → (K · K ᵀ) i i ≡ + 2 * K i i
diagonal zero = refl
diagonal (suc zero) = refl

-- Tolerance ε = u/v = 1/1: 1² · 4 ≤ 1² · 2² · 2 = 8.
tolerance : + 1 * + 1 * energy K ≤ + 1 * + 1 * (+ 2 * (+ 2 * + 2))
tolerance = +≤+ (s≤s (s≤s (s≤s (s≤s z≤n))))

-- Conclusion: 1² · 2 ≤ 1² · 1 + 1² · 2.
retained : + 1 * + 1 * + 2 ≤ + 1 * + 1 * + 1 + + 1 * + 1 * + 2
retained = retained-dimension-projector K K (+ 2) (+ 1) (+ 1) 1 1 2
  (λ ()) refl diagonal diagonal refl tolerance

-- d = 0, E = 0, s = 0, k = r = 1, u = 0, v = 1: both inequality
-- premises hold, since d² k = 0 and u² d² r = 0, but v² r ≤ v² s + u² r
-- reads 1 ≤ 0.
zero-scale-premises :
  (+ 0 * (+ 0 * + 1) ≤ + 0) × (+ 1 * + 1 * + 0 ≤ + 0 * + 0 * (+ 0 * (+ 0 * + 1)))
zero-scale-premises = +≤+ z≤n , +≤+ z≤n

zero-scale-fails : ¬ (+ 1 * + 1 * + 1 ≤ + 1 * + 1 * + 0 + + 0 * + 0 * + 1)
zero-scale-fails (+≤+ ())

{-# OPTIONS --safe --without-K #-}
-- x = 1, orders r < 3, monomials a < 4 (m < n). P = (X−1)³ = −1 + 3X − 3X² + X³ has Hasse derivatives
-- of orders 0, 1, 2 equal to 0 at 1, as `vanishing-polynomial` guarantees for some primitive vector.
module Arithmetic.WeightedPolynomialExample where

import Data.Fin.Base
import Data.Product.Base
open import Data.Fin.Base using (Fin; zero; suc)
open import Arithmetic.WeightedKernel using (Kernel)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (sum)
open import Arithmetic.WeightedPolynomial

P : Fin 4 → ℤ
P zero = -[1+ 0 ]
P (suc zero) = + 3
P (suc (suc zero)) = -[1+ 2 ]
P (suc (suc (suc zero))) = + 1

vanishes : ∀ r → sum (λ a → hasse-matrix 3 4 (+ 1) r a ℤ.* P a) ≡ + 0
vanishes zero = refl
vanishes (suc zero) = refl
vanishes (suc (suc zero)) = refl

-- The existence statement at these sizes: a cutoff degree t and a primitive kernel vector supported on degrees ≤ t.
exists : Data.Product.Base.∃ λ t → Kernel (hasse-matrix 3 4 (+ 1)) Data.Fin.Base.toℕ Data.Fin.Base.toℕ t
exists = vanishing-polynomial (+ 1) (s≤s (s≤s (s≤s (s≤s z≤n))))

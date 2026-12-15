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

------------------------------------------------------------------------
-- Non-constant weights. n = 4 monomials of degrees 0..3 and m = 5 observed orders 0,1,5,6,7 at x = 1:
-- m > n, so the count criterion `m < n` fails, but the orders 5,6,7 exceed every degree and cost almost nothing.
-- With ω t = 2^(7−t) the masses are 128+64+4+2+1 = 199 < 240 = 128+64+32+16.
module Weighted where
  open import Data.Nat.Base using (ℕ; _<_; _≤_)
  open import Data.Nat.Properties using (_≤?_; _<?_)
  open import Data.Fin.Properties using (all?)
  open import Relation.Nullary.Decidable using (from-yes)
  open import Arithmetic.DeterminantBudget using (sumN)
  open import Arithmetic.WeightedCutoff using (geometric; geometric-anti)
  open import Data.Product.Base using (_,_; _×_)

  ρ : Fin 5 → ℕ
  ρ zero = 0
  ρ (suc zero) = 1
  ρ (suc (suc zero)) = 5
  ρ (suc (suc (suc zero))) = 6
  ρ (suc (suc (suc (suc zero)))) = 7

  ω : ℕ → ℕ
  ω = geometric 1 2 7

  masses : (sumN (λ i → ω (ρ i)) ≡ 199) × (sumN (λ a → ω (Data.Fin.Base.toℕ {4} a)) ≡ 240)
  masses = refl , refl

  result : Data.Product.Base.∃ λ t → Kernel (hasse-at 5 4 ρ (+ 1)) Data.Fin.Base.toℕ ρ t
  result = vanishing-polynomial-at ρ (+ 1) ω 7 (geometric-anti 1 2 7 (s≤s z≤n))
    (λ a → Data.Nat.Properties.≤-trans (Data.Nat.Properties.<⇒≤ (Data.Fin.Properties.toℕ<n a)) (s≤s (s≤s (s≤s (s≤s z≤n)))))
    (from-yes (all? λ i → ρ i ≤? 7))
    (from-yes (sumN (λ i → ω (ρ i)) <? sumN (λ a → ω (Data.Fin.Base.toℕ {4} a))))

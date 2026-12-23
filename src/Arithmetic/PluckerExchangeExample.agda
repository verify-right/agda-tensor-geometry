{-# OPTIONS --safe --without-K #-}
-- Executable instance of Arithmetic.PluckerExchange and Arithmetic.ValuatedExchange over ℤ, m = 2.
module Arithmetic.PluckerExchangeExample where

open import Data.Nat.Base using (suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid ZP.+-*-commutativeRing) using (sum)
open import Matrix.Determinant ZP.+-*-commutativeRing using (D; Row)
open import Arithmetic.PluckerExchange ZP.+-*-commutativeRing using (sgn; del)
open import Arithmetic.ValuatedExchange

row : ℤ → ℤ → Row 2
row x y zero = x
row x y (suc zero) = y

s : Vec (Row 2) 1
s = row (+ 1) (+ 2) ∷ []

ts : Vec (Row 2) 3
ts = row (+ 3) (+ 1) ∷ row (+ 0) (+ 5) ∷ row (+ 4) (+ 7) ∷ []

-- The Plücker sum Σ_k (−1)^k det(t_k, s)·det(t̂_k) vanishes.
plucker-sum : ℤ
plucker-sum = sum {3} (λ k → sgn (toℕ k) ℤ.* (D (lookup ts k ∷ s) ℤ.* D (del ts k)))

_ : plucker-sum ≡ + 0
_ = refl

-- Exchange identity: det(a,s)·det B = Σ_j (−1)^j det(b_j,s)·det(a, B∖b_j).
a : Row 2
a = row (+ 3) (+ 1)

B : Vec (Row 2) 2
B = row (+ 0) (+ 5) ∷ row (+ 4) (+ 7) ∷ []

_ : D (a ∷ s) ℤ.* D B ≡ sum {2} (λ j → sgn (toℕ j) ℤ.* (D (lookup B j ∷ s) ℤ.* D (a ∷ del B j)))
_ = refl

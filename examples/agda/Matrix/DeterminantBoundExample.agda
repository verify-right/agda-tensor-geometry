{-# OPTIONS --safe --without-K #-}
-- Checks `det-bound-sum` on M = I + Q, Q = [[0,1/10],[0,0]]: ‖I‖² = 2 ≤ (3/2)², ‖Q‖² = 1/100 ≤ (1/10)²,
-- so 2² · det(M)² = 4 ≤ ((8/5)²)² = 4096/625.
module Matrix.DeterminantBoundExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _/_)
import Data.Rational.Properties as QP
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.RationalAMGM using (ν; qpow)
open import Matrix.FrobeniusTriangle using (frob)
open import Matrix.DeterminantBound using (det-bound-sum)
open import Matrix.Determinant QP.+-*-commutativeRing using (det)

I Q M : Fin 2 → Fin 2 → ℚ
I zero zero = 1ℚ
I zero (suc zero) = 0ℚ
I (suc zero) zero = 0ℚ
I (suc zero) (suc zero) = 1ℚ
Q zero (suc zero) = (+ 1) / 10
Q _ _ = 0ℚ
M i j = I i j ℚ.+ Q i j

a b : ℚ
a = (+ 3) / 2
b = (+ 1) / 10

bound : qpow (ν 2) 2 ℚ.* (det M ℚ.* det M) ≤ qpow ((a ℚ.+ b) ℚ.* (a ℚ.+ b)) 2
bound = det-bound-sum I Q M a b (toWitness {a? = 0ℚ QP.<? a} tt) (toWitness {a? = 0ℚ QP.<? b} tt)
  (toWitness {a? = frob I QP.≤? a ℚ.* a} tt) (toWitness {a? = frob Q QP.≤? b ℚ.* b} tt) (λ i j → refl)

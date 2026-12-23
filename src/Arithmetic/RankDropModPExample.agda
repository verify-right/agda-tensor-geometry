{-# OPTIONS --safe --without-K #-}
-- The Smith form diag(2, 6) is its own certificate (U = V = I). Modulo 3 the rank deficiency is 2 − rank = 1.
module Arithmetic.RankDropModPExample where

open import Data.Nat.Base using (_+_; _∸_)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Integer.Divisibility.Signed using (divides)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ZP
import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) as ZM
open import Matrix.Equivalence ZP.+-*-commutativeRing using (refl-equivalent)
open import Integer.Smith using (Result; no-rows; pivot)

prime3 : Prime 3
prime3 = toWitness {a? = prime? 3} _

A : ZM.Matrix 2 2
A zero zero = + 2
A zero (suc zero) = + 0
A (suc zero) zero = + 0
A (suc zero) (suc zero) = + 6

D₁ : ZM.Matrix 1 1
D₁ zero zero = + 6

D₂ : ZM.Matrix 0 0
D₂ ()

certificate : Result A
certificate = record
  { D = A
  ; equivalent = refl-equivalent
  ; normal = pivot 1 D₁
      (λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl })
      (λ { zero zero → divides (+ 3) refl })
      (pivot 5 D₂ (λ { zero zero → refl }) (λ ()) (no-rows D₂)) }

import Arithmetic.RankDropModP certificate as RD
open import Arithmetic.RankDropModP certificate using () 

-- rank(A mod 3) = 1.
deficiency-example : 2 ∸ RD.Modulo.rank-mod 1 prime3 ≡ 1
deficiency-example = RD.Modulo.rank-deficiency 1 prime3

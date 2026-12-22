{-# OPTIONS --safe --without-K #-}
-- q = 2, L = 1 over ℕ, with C = [[0, 2], [3, 5]].
-- C (suc zero) (suc zero) = 5 is apart from zero, so S C is not the zero tensor.
module Arithmetic.SquareSupplyAliveExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Arithmetic.SquareSupplyTensor +-*-commutativeSemiring as Supply
open import Arithmetic.SquareSupplyAlive +-*-commutativeSemiring as SupplyAlive
open import Tensor.Zero +-*-commutativeSemiring using (IsZero)

open Supply.At 2 1 using (S)
open SupplyAlive.Alive 2 1 using (index; entry; alive)

C : Fin 2 → Fin 2 → ℕ
C zero zero = 0
C zero (suc _) = 2
C (suc _) zero = 3
C (suc _) (suc _) = 5

h k : Fin 2
h = suc zero
k = suc zero

ℓ : Fin 1
ℓ = zero

-- The matched entry of S at (h, h, k, k, (ℓ, ℓ)) is C h k = 5.
matched-entry : S C (index h k ℓ) ≡ 5
matched-entry = entry C h k ℓ

-- 5 is apart from zero, so S C is not the zero tensor.
S-not-zero : ¬ IsZero (S C)
S-not-zero = alive C h k ℓ (λ ())

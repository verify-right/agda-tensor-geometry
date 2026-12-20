{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareStar` over ℕ with q = 2 and C = [[0, 2], [3, 5]], which has a zero weight.
-- The four-wire star evaluates by computation to T_C.
module Arithmetic.SquareStarExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-semiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareStar +-*-semiring using (centre; star)

C : Fin 2 → Fin 2 → ℕ
C zero zero = 0
C zero (suc _) = 2
C (suc _) zero = 3
C (suc _) (suc _) = 5

-- Diagonal entries give C(x_a, x_b), including the zero weight C(0, 0).
zero-weight : star (centre C) zero zero zero zero ≡ 0
zero-weight = refl

diagonal : star (centre C) (suc zero) (suc zero) zero zero ≡ 3
diagonal = refl

-- An off-diagonal pair gives 0.
off : star (centre C) zero (suc zero) (suc zero) (suc zero) ≡ 0
off = refl

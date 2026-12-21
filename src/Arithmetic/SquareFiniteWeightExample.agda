{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareFiniteWeight` over ℤ. The sign matrix on Fin 2 has
-- entries ±1, and each entry times itself is 1ℤ, so the matrix is its own
-- inverse. Both weight functions agree with it on Fin 2. Outside that
-- square, and for the empty square q = 0, both functions are 1ℤ.
module Arithmetic.SquareFiniteWeightExample where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Integer.Base using (ℤ; _*_; 1ℤ; -1ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight; entry; inverse)
open import Arithmetic.SquareFiniteWeight +-*-commutativeRing using (weight)

-- [[1, −1], [−1, 1]].
sign : Fin 2 → Fin 2 → ℤ
sign zero    zero    = 1ℤ
sign zero    (suc _) = -1ℤ
sign (suc _) zero    = -1ℤ
sign (suc _) (suc _) = 1ℤ

sign-square : ∀ i j → sign i j * sign i j ≡ 1ℤ
sign-square zero       zero       = refl
sign-square zero       (suc zero) = refl
sign-square (suc zero) zero       = refl
sign-square (suc zero) (suc zero) = refl

w : Weight (ℕ × ℕ)
w = weight sign sign sign-square

on-entry : ∀ i j → entry w (toℕ i , toℕ j) ≡ sign i j
on-entry zero       zero       = refl
on-entry zero       (suc zero) = refl
on-entry (suc zero) zero       = refl
on-entry (suc zero) (suc zero) = refl

on-inverse : ∀ i j → inverse w (toℕ i , toℕ j) ≡ sign i j
on-inverse zero       zero       = refl
on-inverse zero       (suc zero) = refl
on-inverse (suc zero) zero       = refl
on-inverse (suc zero) (suc zero) = refl

-- Label (1, 0) is inside the square; the two factors cancel.
cancelled : entry w (1 , 0) * inverse w (1 , 0) ≡ 1ℤ
cancelled = refl

-- 2 is not strictly below 2.
outside-row : entry w (2 , 0) ≡ 1ℤ
outside-row = refl

outside-column : inverse w (0 , 2) ≡ 1ℤ
outside-column = refl

-- q = 0. There is no matrix entry, and every label reads 1ℤ.
none : Fin 0 → Fin 0 → ℤ
none ()

vacuous : ∀ i j → none i j * none i j ≡ 1ℤ
vacuous ()

empty : Weight (ℕ × ℕ)
empty = weight none none vacuous

empty-at : entry empty (0 , 0) ≡ 1ℤ
empty-at = refl

empty-far : inverse empty (4 , 7) ≡ 1ℤ
empty-far = refl

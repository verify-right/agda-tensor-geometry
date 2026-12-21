{-# OPTIONS --safe --without-K #-}
module Arithmetic.SquareAlphabetExample where

open import Data.Integer.Base using (ℤ; +_; -_; _*_)
open import Data.Integer.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; fromℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareAlphabet +-*-commutativeSemiring
open import Tensor.Legwise using (module Ops)
open Ops +-*-commutativeSemiring using (power)

-- Three copies of the two-letter Hadamard matrix.
H : Fin 2 → Fin 2 → ℤ
H (suc zero) (suc zero) = - (+ 1)
H _ _ = + 1

inv : ∀ i j → H i j * H i j ≡ + 1
inv zero j = refl
inv (suc zero) zero = refl
inv (suc zero) (suc zero) = refl

last : Fin 8
last = fromℕ 7

unit : weights H 3 last last * weights H 3 last last ≡ + 1
unit = units H H inv 3 last last

diagonal : power (square H) 3 (last , last , last , last , tt) ≡ - (+ 1)
diagonal = Relation.Binary.PropositionalEquality.sym
  (square-power H 3 (last , last , last , last , tt))

off : power (square H) 3 (last , zero , last , last , tt) ≡ + 0
off = refl

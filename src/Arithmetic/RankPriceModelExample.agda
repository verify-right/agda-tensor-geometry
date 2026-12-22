{-# OPTIONS --safe --without-K #-}
-- The all-ones 3 × 3 rational matrix is its own entrywise inverse, so its square tensor has rank price
-- 4 × ι 3 = 4 × 2 = 8 at the four vertex sites (n = 2).
module Arithmetic.RankPriceModelExample where

open import Data.Rational.Base using (1ℚ; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Nat.Base using (ℕ)
open import Arithmetic.ProductCarrier using (M; ι)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.RankPrice using (price)
open import Arithmetic.RankPriceModel using (price-square)
open import Arithmetic.RankPricePush using (yv)
open import Arithmetic.TensorFlattening using (QS)
open import Arithmetic.SquareAlphabet QS using (square)
open import Data.Fin.Base using (Fin)
open import Data.Rational.Base using (ℚ)

ones : ∀ n → Fin n → Fin n → ℚ
ones _ _ _ = 1ℚ

rank-price-of-ones : price yv (square (ones 3)) ≡ (4 × ι 3)
rank-price-of-ones = price-square 2 (ones 3) (ones 3) (λ _ _ → refl)

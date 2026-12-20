{-# OPTIONS --safe --without-K #-}
-- Computed instance of `Arithmetic.ProductPerturbation`.
--
-- x = [3, 2, −1] and y = [2, 3, −2], with B = 3 and e = 1. The products are −6 and −12, so the
-- difference is 6, and the bound is 3 · 1 · 3² = 27.
module Arithmetic.ProductPerturbationExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Properties using (_≤?_)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _-_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HeightCalculus using (Bound)
open import Arithmetic.ProductPerturbation

ps : List (ℤ × ℤ)
ps = (+ 3 , + 2) ∷ (+ 2 , + 3) ∷ (-[1+ 0 ] , -[1+ 1 ]) ∷ []

difference : prod (lefts ps) - prod (rights ps) ≡ + 6
difference = refl

ps-close : All (Close 3 1) ps
ps-close = close (from-yes (3 ≤? 3)) (from-yes (2 ≤? 3)) (from-yes (1 ≤? 1))
         ∷ close (from-yes (2 ≤? 3)) (from-yes (3 ≤? 3)) (from-yes (1 ≤? 1))
         ∷ close (from-yes (1 ≤? 3)) (from-yes (2 ≤? 3)) (from-yes (1 ≤? 1))
         ∷ []

-- ∣6∣ ≤ 27.
example : Bound 27 (prod (lefts ps) - prod (rights ps))
example = product-perturbation ps ps-close

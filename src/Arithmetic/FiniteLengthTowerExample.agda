{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.FiniteLengthTower.
--
-- The vectors (1,2), (1,3), (2,3) have squared norms 5, 10, 13. Their prime
-- factors 5, 2·5, 13 give one tower ℚ[√13][√5][√2] in which all three have
-- lengths: √5, √2·√5 = √10 and √13. The vector (1,3) is in K, contrary to the
-- tower ℚ[√5][√2] of Arithmetic.RadicalTowerOrderExample, which lacks only
-- √13. A tower for all rational vectors does not exist; this one is built
-- for the given finite list.
module Arithmetic.FiniteLengthTowerExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.FiniteLengthTower
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

n : ℕ → ℚ
n k = (+ k) / 1

vs : List Point
vs = (n 1 , n 2) ∷ (n 1 , n 3) ∷ (n 2 , n 3) ∷ []

T : FiniteTower vs
T = finite-tower vs

-- The radicands of the tower.
radicands-are : FiniteTower.radicands T ≡ 5 ∷ 2 ∷ 13 ∷ []
radicands-are = refl

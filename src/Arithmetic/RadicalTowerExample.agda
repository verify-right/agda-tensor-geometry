{-# OPTIONS --safe --without-K #-}
module Arithmetic.RadicalTowerExample where

open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.RadicalTower
open import Arithmetic.Squarefree using (sf)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (refl; _≢_)

module T2 = CommutativeRing (Tower (2 ∷ []))

module T8 = CommutativeRing (Tower (sf 8 (λ ()) ∷ []))

-- √2 · √2 = 2.
sqrt2-sq : rt [] 2 T2.* rt [] 2 T2.≈ inj (2 ∷ []) (ℕ→ℚ 2)
sqrt2-sq = rt-sq [] 2

-- √8 = root 8 · √(sf 8), and its square is 8.
sqrt8-sq : √ [] 8 (λ ()) T8.* √ [] 8 (λ ()) T8.≈ inj (sf 8 (λ ()) ∷ []) (ℕ→ℚ 8)
sqrt8-sq = √-sq [] 8 (λ ())

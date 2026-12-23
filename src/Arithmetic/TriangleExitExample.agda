{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.TriangleExit. The point z with coordinates
-- (1, 1) moves toward x with coordinates (-1, 1); the first coordinate
-- reaches 0 at s = 1/2.
module Arithmetic.TriangleExitExample where

open import Arithmetic.TriangleExit
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

one minusOne half : ℚ
one = (+ 1) / 1
minusOne = (-[1+ 0 ]) / 1
half = (+ 1) / 2

coords : List Coord
coords = (one , minusOne) ∷ (one , one) ∷ []

0≤one : 0ℚ ≤ one
0≤one = Q.nonNegative⁻¹ one

param : Maybe ℚ
param with exit coords (0≤one ∷ 0≤one ∷ [])
... | inj₁ _ = nothing
... | inj₂ (s , _) = just s

cut-at-half : param ≡ just half
cut-at-half = refl

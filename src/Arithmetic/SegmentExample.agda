{-# OPTIONS --safe --without-K #-}
-- Computed checks for Arithmetic.Segment on the segment from (0,0) to (2,0).
module Arithmetic.SegmentExample where

open import Arithmetic.Segment
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (Dec; yes; no; isYes; isNo)
open import Data.Bool.Base using (Bool; true; false)

q : ℕ → ℚ
q n = (+ n) / 1

-- The midpoint (1,0) lies on the segment, (3,0) and (1,1) do not.
mid-in : isYes (seg? (0ℚ , 0ℚ) (q 2 , 0ℚ) (q 1 , 0ℚ)) ≡ true
mid-in = refl

beyond-out : isYes (seg? (0ℚ , 0ℚ) (q 2 , 0ℚ) (q 3 , 0ℚ)) ≡ false
beyond-out = refl

off-out : isYes (seg? (0ℚ , 0ℚ) (q 2 , 0ℚ) (q 1 , q 1)) ≡ false
off-out = refl

-- The point of the segment nearest to (1,1) is (1,0).
nearest : proj₁ (closest (0ℚ , 0ℚ) (q 2 , 0ℚ) (q 1 , q 1)) ≡ (q 1 , 0ℚ)
nearest = refl

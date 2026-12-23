{-# OPTIONS --safe --without-K #-}
-- The triangle (2,0), (0,1), (0,−1) of Arithmetic.ClipDecompExample cut by
-- x ≥ 1, with taxicab lengths. The original perimeter is 3 + 2 + 3 = 8; the
-- clipped walk has the edges (−1,1/2), (0,−1), (1,1/2) of perimeter 4.
module Arithmetic.ClipPerimeterExample where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipDecompExample using (cases; n; u; D; U; p₀)
open import Arithmetic.ClipPerimeter
open import Arithmetic.L1Length
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

perimeters : ∀ {u c p D U} → ClipCases u c p D U → ℚ × ℚ
perimeters (cut _ X) =
  let pc , po , _ = clip-perimeter ℚ-group ℓ¹ ℚ-scaling ℓ¹-homogeneous ℓ¹-total X
  in pc , po
perimeters _ = 0ℚ , 0ℚ

clipped-and-original : perimeters cases ≡ (n 4 , n 8)
clipped-and-original = refl

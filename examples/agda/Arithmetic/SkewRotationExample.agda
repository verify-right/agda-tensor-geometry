{-# OPTIONS --safe --without-K #-}
-- Regression for `Arithmetic.SkewRotation` and `Arithmetic.RectanglePrefix`: both sides are computed and compared by `refl`.
--
--   (2,2) = 2²:  ν = (1,0), ν^c = (2,1), 2 tableaux of 3 boxes;
--   (3,3) = 3²:  ν = (2,0), ν^c = (3,1), 3 tableaux of 4 boxes;  #SYT = 5 = 2² + 1² at m = 3;
--   (3,1)/(1,0) and its rotation (3,2)/(2,0) have 3 tableaux each.
--
-- `outside`: for ν = (3,0), which is not inside 2², the two sides of `skew-rect` are 0 and 1, so the hypothesis is needed.

module Arithmetic.SkewRotationExample where

open import Data.Nat.Base using (z≤n; s≤s; _*_)
import Data.Nat.Properties as ℕₚ
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Vec.Relation.Unary.All using ([]; _∷_)
open import Data.Vec.Relation.Unary.Linked using ([-]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.YoungDiagram using (Partition; rows; _,_; cnt; #SYT; size; one-if)
open import Arithmetic.SkewTableaux using (cntSkew)
open import Arithmetic.PathCutting using (sumParts)
open import Arithmetic.PrefixLaw using (complement)
open import Arithmetic.RectangularSYT using (rect)
open import Arithmetic.SkewRotation
open import Arithmetic.RectanglePrefix

p10 p20 p30 p31 : Partition 2
p10 = (1 ∷ 0 ∷ []) , (z≤n ∷ [-])
p20 = (2 ∷ 0 ∷ []) , (z≤n ∷ [-])
p30 = (3 ∷ 0 ∷ []) , (z≤n ∷ [-])
p31 = (3 ∷ 1 ∷ []) , (s≤s z≤n ∷ [-])

-- (2,2)
rows-22 : rows (complement 2 p10) ≡ 2 ∷ 1 ∷ []
rows-22 = refl

counts-22 : (cntSkew 3 p10 (rect 2 2) ≡ 2) × (cnt 3 (complement 2 p10) ≡ 2)
counts-22 = refl , refl

rotate-22 : cntSkew 3 p10 (rect 2 2) ≡ cnt 3 (complement 2 p10)
rotate-22 = skew-rect 3 2 p10 (s≤s z≤n ∷ z≤n ∷ [])

-- (3,3)
rows-33 : rows (complement 3 p20) ≡ 3 ∷ 1 ∷ []
rows-33 = refl

counts-33 : (cntSkew 4 p20 (rect 2 3) ≡ 3) × (cnt 4 (complement 3 p20) ≡ 3)
counts-33 = refl , refl

rotate-33 : cntSkew 4 p20 (rect 2 3) ≡ cnt 4 (complement 3 p20)
rotate-33 = skew-rect 4 3 p20 (s≤s (s≤s z≤n) ∷ z≤n ∷ [])

-- (3,1)/(1,0) and (3,2)/(2,0)
counts-skew : (cntSkew 3 p10 p31 ≡ 3) × (cntSkew 3 (complement 3 p31) (complement 3 p10) ≡ 3)
counts-skew = refl , refl

-- The prefix identity at m = 2 for 2² and at m = 3 for 3²
prefix-22 : sumParts 2 2 (λ μ → one-if (size (rows μ) ℕₚ.≟ 2) * (#SYT μ * #SYT (complement 2 μ))) ≡ 2
prefix-22 = refl

prefix-33 : sumParts 2 3 (λ μ → one-if (size (rows μ) ℕₚ.≟ 3) * (#SYT μ * #SYT (complement 3 μ))) ≡ 5
prefix-33 = refl

prefix-33-instance : #SYT (rect 2 3)
  ≡ sumParts 2 3 (λ μ → one-if (size (rows μ) ℕₚ.≟ 3) * (#SYT μ * #SYT (complement 3 μ)))
prefix-33-instance = prefix-complement 2 3 3 3 refl

-- The hypothesis ν ⊆ k^a cannot be dropped
outside : (cntSkew 2 p30 (rect 2 2) ≡ 0) × (cnt 2 (complement 2 p30) ≡ 1)
outside = refl , refl

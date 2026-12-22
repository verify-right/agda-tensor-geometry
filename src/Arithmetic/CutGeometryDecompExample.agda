{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.CutGeometryDecomp: the midpoint of (0,0) ∈ A and
-- (2,0) ∈ B splits with weights 1/2 and 1/2.
module Arithmetic.CutGeometryDecompExample where

open import Arithmetic.ConvexSplit using (Point; split)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryDecomp
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; nonNegative)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

O T : Point
O = 0ℚ , 0ℚ
T = (+ 2) / 1 , 0ℚ

A B : Point → Set
A x = x ≡ O
B x = x ≡ T

s = split 1ℚ 1ℚ (nonNegative⁻¹ 1ℚ) (nonNegative⁻¹ 1ℚ)
  where open import Data.Rational.Properties using (nonNegative⁻¹)

D : Decomp (Hull A) (Hull B) _
D = hull-split (mix s (gen (inj₁ refl)) (gen (inj₂ refl)))

weights : (Decomp.P D ≡ (+ 1) / 2) × (Decomp.N D ≡ (+ 1) / 2)
weights = refl , refl

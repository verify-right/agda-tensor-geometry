{-# OPTIONS --safe --without-K #-}
-- Computed instances of `Arithmetic.ProjectionWidth`.
--
-- (−2, 1, 4): width 6, distances 3, 3, 6, so 2 · 6 = 12 = 3 + 3 + 6.
-- (5, 5, 5): all projections tied, both sides 0.
-- (1, 1, 4): two projections tied, width 3, distances 0, 3, 3.
-- The triangle (0, 0), (3, 0), (0, 4) in ℤ² projected by x, y, x + y and
-- x − y gives the triples (0, 3, 0), (0, 0, 4), (0, 3, 4), (0, 3, −4) of
-- widths 3, 4, 4, 7 and perimeters 6, 8, 8, 14, so 2 · 18 = 36. The
-- projection by y ties p and q.
module Arithmetic.ProjectionWidthExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_; _*_; 0ℤ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.ProjectionWidth

-- One triple.
spread-width : width -[1+ 1 ] (+ 1) (+ 4) ≡ + 6
spread-width = refl

spread-perimeter : perimeter -[1+ 1 ] (+ 1) (+ 4) ≡ + 12
spread-perimeter = refl

spread : + 2 * width -[1+ 1 ] (+ 1) (+ 4) ≡ perimeter -[1+ 1 ] (+ 1) (+ 4)
spread = width-perimeter -[1+ 1 ] (+ 1) (+ 4)

tied-width : width (+ 5) (+ 5) (+ 5) ≡ 0ℤ
tied-width = refl

tied-perimeter : perimeter (+ 5) (+ 5) (+ 5) ≡ 0ℤ
tied-perimeter = refl

pair-tied-width : width (+ 1) (+ 1) (+ 4) ≡ + 3
pair-tied-width = refl

pair-tied-perimeter : perimeter (+ 1) (+ 1) (+ 4) ≡ + 6
pair-tied-perimeter = refl

-- A triangle in ℤ² and four integer projections.
Point : Set
Point = ℤ × ℤ

p q r : Point
p = + 0 , + 0
q = + 3 , + 0
r = + 0 , + 4

directions : List (Point → ℤ)
directions = proj₁ ∷ proj₂ ∷ (λ v → proj₁ v + proj₂ v) ∷ (λ v → proj₁ v - proj₂ v) ∷ []

projected-width : sumℤ (λ π → width (π p) (π q) (π r)) directions ≡ + 18
projected-width = refl

projected-perimeter : sumℤ (λ π → perimeter (π p) (π q) (π r)) directions ≡ + 36
projected-perimeter = refl

projected : + 2 * sumℤ (λ π → width (π p) (π q) (π r)) directions
          ≡ sumℤ (λ π → perimeter (π p) (π q) (π r)) directions
projected = projection-sum directions p q r

-- The same projections as an explicit list of triples.
triples : List (ℤ × ℤ × ℤ)
triples = (+ 0 , + 3 , + 0) ∷ (+ 0 , + 0 , + 4) ∷ (+ 0 , + 3 , + 4) ∷ (+ 0 , + 3 , -[1+ 3 ]) ∷ []

triples-perimeter : sumℤ (λ t → perimeter (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t))) triples ≡ + 36
triples-perimeter = refl

triples-sum : + 2 * sumℤ (λ t → width (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t))) triples
            ≡ sumℤ (λ t → perimeter (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t))) triples
triples-sum = triple-sum triples

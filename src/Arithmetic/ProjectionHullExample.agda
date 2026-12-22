{-# OPTIONS --safe --without-K #-}
-- A worked instance of lower / upper / add,
-- reusing the length-2 endpoint and coefficient data of
-- Arithmetic.SegmentExtremaExample: X = (2, 2), Y = (8, 8), c = (1, 1).
module Arithmetic.ProjectionHullExample where

open import Arithmetic.ProjectionHull using (Site; site; Hull; lower; upper; add; minProj; maxProj; proj)
open import Arithmetic.SegmentExtrema using (dot)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _≤_; _⊓_; _⊔_)
open import Data.List.Base using ([]) renaming (_∷_ to _∷ₗ_)
open import Data.List.NonEmpty using (_∷_)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

coeff : Fin 2 → ℤ
coeff zero       = + 1
coeff (suc zero) = + 1

ptsX : Fin 2 → ℤ
ptsX zero       = + 2
ptsX (suc zero) = + 2

ptsY : Fin 2 → ℤ
ptsY zero       = + 8
ptsY (suc zero) = + 8

-- The first site: Z = (5, 5), weights 1, 1, denominator 2.
ptsZ₁ : Fin 2 → ℤ
ptsZ₁ zero       = + 5
ptsZ₁ (suc zero) = + 5

combo₁ : ∀ i → (+ 2) * ptsZ₁ i ≡ (+ 1) * ptsX i + (+ 1) * ptsY i
combo₁ zero       = refl
combo₁ (suc zero) = refl

site₁ : Site coeff ptsX ptsY
site₁ = site ptsZ₁ 1 1 2 refl (λ ()) combo₁

-- The second site: Z = (8, 8), weights 0, 1, denominator 1 (the Y
-- endpoint itself).
ptsZ₂ : Fin 2 → ℤ
ptsZ₂ zero       = + 8
ptsZ₂ (suc zero) = + 8

combo₂ : ∀ i → (+ 1) * ptsZ₂ i ≡ (+ 0) * ptsX i + (+ 1) * ptsY i
combo₂ zero       = refl
combo₂ (suc zero) = refl

site₂ : Site coeff ptsX ptsY
site₂ = site ptsZ₂ 0 1 1 refl (λ ()) combo₂

hull₁ : Hull coeff ptsX ptsY
hull₁ = site₁ ∷ []

hull₂ : Hull coeff ptsX ptsY
hull₂ = site₂ ∷ (site₁ ∷ₗ [])

lower-example : (dot coeff ptsX ⊓ dot coeff ptsY) ≤ minProj coeff ptsX ptsY hull₁
lower-example = lower coeff ptsX ptsY hull₁

upper-example : maxProj coeff ptsX ptsY hull₁ ≤ (dot coeff ptsX ⊔ dot coeff ptsY)
upper-example = upper coeff ptsX ptsY hull₁

add-example :
  (minProj coeff ptsX ptsY hull₂ ≡
    proj coeff ptsX ptsY site₂ ⊓
      minProj coeff ptsX ptsY hull₁) ×
  (maxProj coeff ptsX ptsY hull₂ ≡
    proj coeff ptsX ptsY site₂ ⊔
      maxProj coeff ptsX ptsY hull₁) ×
  (dot coeff ptsX ⊓ dot coeff ptsY) ≤ minProj coeff ptsX ptsY hull₂ ×
  maxProj coeff ptsX ptsY hull₂ ≤ (dot coeff ptsX ⊔ dot coeff ptsY)
add-example = add coeff ptsX ptsY site₂ hull₁

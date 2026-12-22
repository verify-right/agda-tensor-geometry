{-# OPTIONS --safe --without-K #-}
-- Worked instances of Arithmetic.SegmentExtrema.bound-lo / bound-hi / dot-between.
module Arithmetic.SegmentExtremaExample where

open import Arithmetic.SegmentExtrema using (bound-lo; bound-hi; dot-between; dot)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _≤_; _⊓_; _⊔_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Weights 1, 1, denominator 2, endpoints + 2 and + 8, image + 5.
-- + 2 * + 5 ≡ + 1 * + 2 + + 1 * + 8  (10 ≡ 2 + 8), checked by refl.
lo-example : (+ 2 ⊓ + 8) ≤ + 5
lo-example = bound-lo {a = 1} {b = 1} {d = 2} refl (λ ()) {x = + 2} {y = + 8} {z = + 5} refl

hi-example : + 5 ≤ (+ 2 ⊔ + 8)
hi-example = bound-hi {a = 1} {b = 1} {d = 2} refl (λ ()) {x = + 2} {y = + 8} {z = + 5} refl

-- The endpoints swapped: the same combination now takes the other branch
-- of ⊓ and ⊔.
-- + 2 * + 5 ≡ + 1 * + 8 + + 1 * + 2  (10 ≡ 8 + 2), checked by refl.
lo-example-swapped : (+ 8 ⊓ + 2) ≤ + 5
lo-example-swapped = bound-lo {a = 1} {b = 1} {d = 2} refl (λ ()) {x = + 8} {y = + 2} {z = + 5} refl

hi-example-swapped : + 5 ≤ (+ 8 ⊔ + 2)
hi-example-swapped = bound-hi {a = 1} {b = 1} {d = 2} refl (λ ()) {x = + 8} {y = + 2} {z = + 5} refl

-- A length-2 dot product with the same weights, denominator and endpoint
-- pair in each coordinate: X = (2, 2), Y = (8, 8), Z = (5, 5), c = (1, 1).
coeff : Fin 2 → ℤ
coeff zero          = + 1
coeff (suc zero)    = + 1

ptsX : Fin 2 → ℤ
ptsX zero          = + 2
ptsX (suc zero)    = + 2

ptsY : Fin 2 → ℤ
ptsY zero          = + 8
ptsY (suc zero)    = + 8

ptsZ : Fin 2 → ℤ
ptsZ zero          = + 5
ptsZ (suc zero)    = + 5

combo : ∀ i → (+ 2) * ptsZ i ≡ (+ 1) * ptsX i + (+ 1) * ptsY i
combo zero       = refl
combo (suc zero) = refl

dot-example : (dot coeff ptsX ⊓ dot coeff ptsY) ≤ dot coeff ptsZ
            × dot coeff ptsZ ≤ (dot coeff ptsX ⊔ dot coeff ptsY)
dot-example = dot-between {n = 2} {a = 1} {b = 1} {d = 2} refl (λ ()) coeff ptsX ptsY ptsZ combo

{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ConvexMinkowski in ℚ²: the point (1/2, 0) of the zonotope [0, e],
-- e = (1,0), is a convex combination of the subset sums 0 and e.
module Arithmetic.ConvexMinkowskiExample where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.ConvexClipTransportVec
open import Arithmetic.ConvexMinkowski
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  half : ℚ
  half = (+ 1) / 2

  pt2 : ℚ → ℚ → Vec ℚ 2
  pt2 a c = a ∷ c ∷ []

  e : Vec ℚ 2
  e = pt2 1ℚ 0ℚ

open Mink (ℚ^ 2)
open Calc (ℚ^ 2)

seg : Conv (Pair e) (pt2 half 0ℚ)
seg = conv-mix {x = pt2 0ℚ 0ℚ} {y = e} half half
  (Q.nonNegative⁻¹ half) (Q.nonNegative⁻¹ half) refl (gen (inj₁ refl)) (gen (inj₂ refl))

zonotope-point : Zono (e ∷ []) (pt2 half 0ℚ)
zonotope-point = pt2 half 0ℚ , pt2 0ℚ 0ℚ , seg , refl , refl

as-hull : Conv (SS (e ∷ [])) (pt2 half 0ℚ)
as-hull = zono→conv (e ∷ []) zonotope-point

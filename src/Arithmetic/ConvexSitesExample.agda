{-# OPTIONS --safe --without-K #-}
-- A triangle with weights 1/2, 1/4, 1/4 and a redundant zero term.
module Arithmetic.ConvexSitesExample where

open import Arithmetic.ConvexSplit using (Point)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; inside; outside)
open import Data.Vec.Base using ([]; _∷_; here; there)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  xy : Fin 3 → Point
  xy zero = 0ℚ , 0ℚ
  xy (suc zero) = 1ℚ , 0ℚ
  xy (suc (suc zero)) = 0ℚ , 1ℚ

  triangle : Subset 3
  triangle = inside ∷ inside ∷ inside ∷ []

  quarter = ½ * ½

open import Arithmetic.ConvexSites xy triangle (zero , here)

terms : List Term
terms = ((zero , here) , ½ , Q.nonNegative⁻¹ ½) ∷
  ((suc zero , there here) , quarter , Q.nonNegative⁻¹ quarter) ∷
  ((suc (suc zero) , there (there here)) , quarter , Q.nonNegative⁻¹ quarter) ∷
  ((zero , here) , 0ℚ , Q.≤-refl) ∷ []

total : mass terms ≡ 1ℚ
total = refl

interior : place terms (root terms) ≡ (quarter , quarter)
interior = output terms total

original-mask : base terms ≡ outside ∷ outside ∷ outside ∷ outside ∷ triangle
original-mask = refl

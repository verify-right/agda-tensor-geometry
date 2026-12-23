{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ClipWidthCut.hull-add: the site (1/2, 0) lies in the hull of the
-- sites (0,0), (1,0), so adding it leaves the site hull unchanged.
module Arithmetic.ClipWidthCutExample where

open import Arithmetic.ClipWidthCut
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∪_; _∈_)
open import Data.Fin.Subset.Properties using (x∈⁅y⁆⇒x≡y; x∈⁅x⁆; x∈p∪q⁺)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; _≤_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

open Calc QPlane using (Conv; gen; conv-mix)

private
  ½ : ℚ
  ½ = (+ 1) / 2

pts : Fin 3 → Point
pts zero = 0ℚ , 0ℚ
pts (suc zero) = 1ℚ , 0ℚ
pts (suc (suc zero)) = ½ , 0ℚ

Z C : Subset 3
Z = ⁅ zero ⁆ ∪ ⁅ suc zero ⁆
C = ⁅ suc (suc zero) ⁆

private
  nn : 0ℚ ≤ ½
  nn = toWitness {a? = 0ℚ Q.≤? ½} tt

  mid : Conv (sites pts Z) (½ , 0ℚ)
  mid = conv-mix {W = sites pts Z} {x = pts zero} {y = pts (suc zero)} ½ ½ nn nn refl
    (gen (zero , x∈p∪q⁺ {p = ⁅ zero ⁆} {q = ⁅ suc zero ⁆} (inj₁ (x∈⁅x⁆ {n = 3} zero)) , refl))
    (gen (suc zero , x∈p∪q⁺ {p = ⁅ zero ⁆} {q = ⁅ suc zero ⁆} (inj₂ (x∈⁅x⁆ {n = 3} (suc zero))) , refl))

  inside : ∀ {z} → z ∈ C → Conv (sites pts Z) (pts z)
  inside {z} m rewrite x∈⁅y⁆⇒x≡y (suc (suc zero)) m = mid

hulls-agree : _≈ʰ_ pts (Z ∪ C) Z
hulls-agree = hull-add pts Z C inside

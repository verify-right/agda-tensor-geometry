{-# OPTIONS --safe --without-K #-}
-- Rational instance of the zonal-kernel circle integral: G = ℚ with the
-- ℓ¹ length ℓ(e₁,e₂) = |e₁| + |e₂|, which satisfies ℓ(c·e) = |c|·ℓ(e).
-- Discharges the `ZonalKernel` hypothesis of Arithmetic.CircleIntegralRad.
module Arithmetic.CircleIntegralRadQ where

import Arithmetic.CircleIntegral as CI
open CI using (ScaleMul)
import Arithmetic.CircleIntegralRad as Rad
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.ZonalKernel using (zonal-kernel)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as R using (ℚ; ∣_∣)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; cong₂; trans; sym; cong)

ℓ¹ : Vec → ℚ
ℓ¹ (a , b) = ∣ a ∣ R.+ ∣ b ∣

ℓ¹-scale : ∀ c a b → ℓ¹ (c R.* a , c R.* b) ≡ ∣ c ∣ R.* ℓ¹ (a , b)
ℓ¹-scale c a b = trans (cong₂ R._+_ (Q.∣p*q∣≡∣p∣*∣q∣ c a) (Q.∣p*q∣≡∣p∣*∣q∣ c b))
  (sym (Q.*-distribˡ-+ (∣ c ∣) (∣ a ∣) (∣ b ∣)))

ℚ-D : DistribOverSum ℚ-group ℚ-scaling
ℚ-D a x y = Q.*-distribˡ-+ a x y

ℚ-M : ScaleMul ℚ-group ℚ-scaling
ℚ-M a b x = sym (Q.*-assoc a b x)

ℚ-kernel : Rad.ZonalKernel ℚ-group ℚ-scaling ℓ¹
ℚ-kernel = zonal-kernel ℚ-group ℚ-scaling ℓ¹ ℓ¹-scale ℚ-D ℚ-M

ℚ-CI : CI.Interface.CircleIntegral ℚ-group ℚ-scaling ℓ¹
ℚ-CI = Rad.Build.Rad-CI ℚ-group ℚ-scaling ℓ¹ ℚ-D ℚ-M ℚ-kernel

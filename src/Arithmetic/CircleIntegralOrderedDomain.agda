{-# OPTIONS --safe --without-K #-}
-- Zonal-kernel circle integral with values in an ordered domain K ⊇ ℚ and the
-- Euclidean length ℓ(e) = √(e₁² + e₂²) of rational vectors.
-- No constructive reals are used: ℓ takes values in K, and K = Rad
-- (Arithmetic.RadicalUnion) supplies every such length
-- (Arithmetic.RadicalUnionRoots.rad-total-length).
--
-- `ℓ-scale`: ℓ(c·e) = |c| ⊙ ℓ(e) for every rational c, from homogeneity for
-- c ≥ 0 (Arithmetic.LengthHomogeneity), invariance under negation and uniqueness
-- of lengths (Arithmetic.LengthLaws).
module Arithmetic.CircleIntegralOrderedDomain where

import Arithmetic.CircleIntegral as CI
import Arithmetic.CircleIntegralRad as RadCI
open import Arithmetic.ConvexSplit using (Point; scale)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws; neg)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.ZonalKernel using (zonal-kernel)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as R using (ℚ; ∣_∣; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- ℓ(c·e) = |c| ⊙ ℓ(e), for any lengths with nonnegative homogeneity.
module Scale (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
             (H : Homogeneous G L S) where
  open LengthLaws L
  open Homogeneous H
  open Scaling S using (_⊙_)

  -- transport of IsLen along equality of points
  transp : ∀ {v w a} → v ≡ w → IsLen v a → IsLen w a
  transp refl h = h

  ℓ-scale : (ℓ : Point → OrderedAbelianGroup.Carrier G) → (∀ e → IsLen e (ℓ e)) →
            ∀ c x y → ℓ (c R.* x , c R.* y) ≡ ∣ c ∣ ⊙ ℓ (x , y)
  ℓ-scale ℓ spec c x y with Q.∣p∣≡p∨∣p∣≡-p c
  ... | inj₁ eq = len-unique (spec _)
        (subst-pt (scale-len (Q.0≤∣p∣ c) (spec (x , y))))
    where
      subst-pt : IsLen (scale ∣ c ∣ (x , y)) (∣ c ∣ ⊙ ℓ (x , y)) →
                 IsLen (c R.* x , c R.* y) (∣ c ∣ ⊙ ℓ (x , y))
      subst-pt h = transp (cong₂ _,_ (cong (R._* x) eq) (cong (R._* y) eq)) h
  ... | inj₂ eq = len-unique (spec _)
        (transp pt (len-neg (scale-len (Q.0≤∣p∣ c) (spec (x , y)))))
    where
      pt : neg (scale ∣ c ∣ (x , y)) ≡ (c R.* x , c R.* y)
      pt = cong₂ _,_ (trans (cong R.-_ (cong (R._* x) eq)) (nl x)) (trans (cong R.-_ (cong (R._* y) eq)) (nl y))
        where nl : ∀ z → R.- ((R.- c) R.* z) ≡ c R.* z
              nl = nl′ c
                where nl′ : ∀ c z → R.- ((R.- c) R.* z) ≡ c R.* z
                      nl′ = solve-∀

-- The instance for an ordered domain K with embedding E and total length ℓ.
module Instance (K : OrderedDomain) (E : Embedding K)
                (ℓ : Point → OrderedDomain.Carrier K)
                (spec : ∀ e → Lengths.IsLenK K E e (ℓ e)) where
  private
    module Len = Lengths K E
    module KL = Lemmas K
  open OrderedDomain K
  open Lemmas K
  open S using (solve; _:+_; _:*_; _:=_)
  open Embedding E

  G : OrderedAbelianGroup lzero lzero
  G = Len.group

  S : Scaling G
  S = Len.scaling

  ℓ-scale′ : ∀ c x y → ℓ (c R.* x , c R.* y) ≡ Scaling._⊙_ S ∣ c ∣ (ℓ (x , y))
  ℓ-scale′ = Scale.ℓ-scale G Len.lengths S Len.homogeneous ℓ spec

  D : DistribOverSum G S
  D a x y = dist (ι a) x y
    where dist : ∀ a x y → a * (x + y) ≡ a * x + a * y
          dist = λ a x y → solve 3 (λ a x y → (a :* (x :+ y)) := ((a :* x) :+ (a :* y))) refl a x y

  M : CI.ScaleMul G S
  M a b x = trans (assoc (ι a) (ι b) x) (cong (_* x) (sym (ι-* a b)))
    where assoc : ∀ a b x → a * (b * x) ≡ (a * b) * x
          assoc = λ a b x → solve 3 (λ a b x → (a :* (b :* x)) := ((a :* b) :* x)) refl a b x

  kernel : RadCI.ZonalKernel G S ℓ
  kernel = zonal-kernel G S ℓ ℓ-scale′ D M

  CI-inst : CI.Interface.CircleIntegral G S ℓ
  CI-inst = RadCI.Build.Rad-CI G S ℓ D M kernel

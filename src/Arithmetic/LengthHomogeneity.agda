{-# OPTIONS --safe --without-K #-}
-- Homogeneity of lengths under nonnegative scaling.
--
-- `Homogeneous G L S`: ‖t·v‖ = t ⊙ ‖v‖ for t ≥ 0. It is not a consequence of
-- Arithmetic.LengthLaws, which relate lengths only through Minkowski's
-- inequality and negation.
--
-- Theorem `split-additive`. If e is cut as t·e + (1−t)·e with 0 ≤ t ≤ 1, then
-- ‖e‖ = ‖t·e‖ + ‖(1−t)·e‖. This discharges the additivity hypothesis of
-- Arithmetic.ClipChord. Theorem `ℚ-homogeneous`: squares in ℚ
-- (Arithmetic.EuclidLength) are homogeneous with scalar action by
-- multiplication.
module Arithmetic.LengthHomogeneity where

open import Arithmetic.ConvexSplit using (Point; scale)
open import Arithmetic.EuclidLength using (IsLength; norm²)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling; ℚ-group; ℚ-scaling)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; NonNegative; nonNegative)
import Data.Rational.Base as R
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G) where
  open OrderedAbelianGroup G
  open LengthLaws L
  open Scaling S

  record Homogeneous : Set where
    field
      scale-len : ∀ {t v a} → 0ℚ R.≤ t → IsLen v a → IsLen (scale t v) (t ⊙ a)

  split-additive : Homogeneous → ∀ {t e z x y} → 0ℚ R.≤ t → t R.≤ 1ℚ →
    IsLen e z → IsLen (scale t e) x → IsLen (scale (1ℚ R.- t) e) y → z ≡ x + y
  split-additive H {t} {z = z} {x} {y} 0≤t t≤1 le lx ly =
    trans (sym (⊙-one z))
      (trans (cong (_⊙ z) (sym (lem t)))
        (trans (⊙-+ t (1ℚ R.- t) z)
          (cong₂ _+_ (sym (len-unique lx (scale-len 0≤t le)))
                     (sym (len-unique ly (scale-len 0≤1-t le))))))
    where
    open Homogeneous H
    lem : ∀ t → t R.+ (1ℚ R.- t) ≡ 1ℚ
    lem = solve-∀
    0≤1-t : 0ℚ R.≤ 1ℚ R.- t
    0≤1-t = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ t)))
              (Q.+-monoˡ-≤ (R.- t) t≤1)

ℚ-homogeneous : Homogeneous ℚ-group ℚLengths ℚ-scaling
ℚ-homogeneous = record { scale-len = λ { {t} {x , y} {a} 0≤t A → record
  { nonneg = Q.nonNegative⁻¹ (t * a) {{Q.nonNeg*nonNeg⇒nonNeg t {{nonNegative 0≤t}} a {{nonNegative (IsLength.nonneg A)}}}}
  ; square = trans (sq t a) (trans (cong (t * t *_) (IsLength.square A)) (sq′ t x y)) } } }
  where
  sq : ∀ t a → (t * a) * (t * a) ≡ (t * t) * (a * a)
  sq = solve-∀
  sq′ : ∀ t x y → (t * t) * (x * x R.+ y * y) ≡ (t * x) * (t * x) R.+ (t * y) * (t * y)
  sq′ = solve-∀

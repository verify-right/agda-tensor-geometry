{-# OPTIONS --safe --without-K #-}
-- Ordered abelian groups with propositional equality: the carrier of
-- lengths, widths and excesses in Arithmetic.CutStep and
-- Arithmetic.FiniteHullBound. Coordinates, orientation and hulls stay
-- rational; only the values w X, δ X and e X = w X − δ X live in the
-- carrier, so a length need not be rational (Arithmetic.EuclidLength).
--
-- The monoid is the one demanded by Arithmetic.PathHull.Geometry
-- (a commutative monoid with a compatible preorder), enriched by
-- inverses for the excess e X = w X − δ X.
module Arithmetic.OrderedGroup where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Structures using (IsCommutativeMonoid; IsMonoid; IsSemigroup; IsMagma)
import Data.Rational.Base as R
import Level
import Data.Rational.Properties as Q
open import Level using (Level; suc; _⊔_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; isEquivalence)

record OrderedAbelianGroup (c ℓ : Level) : Set (suc (c ⊔ ℓ)) where
  infix 4 _≤_
  infixl 6 _+_
  field
    Carrier : Set c
    _≤_     : Carrier → Carrier → Set ℓ
    _+_     : Carrier → Carrier → Carrier
    0#      : Carrier
    -_      : Carrier → Carrier
    +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm  : ∀ x y → x + y ≡ y + x
    +-identityˡ : ∀ x → 0# + x ≡ x
    +-inverseʳ  : ∀ x → x + - x ≡ 0#
    ≤-reflexive : ∀ {x y} → x ≡ y → x ≤ y
    ≤-trans     : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    ≤-antisym   : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
    +-mono-≤    : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)

  _-_ : Carrier → Carrier → Carrier
  x - y = x + - y

  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl = ≤-reflexive refl

  +-identityʳ : ∀ x → x + 0# ≡ x
  +-identityʳ x = trans (+-comm x 0#) (+-identityˡ x)

  commutativeMonoid : CommutativeMonoid c c
  commutativeMonoid = record
    { Carrier = Carrier ; _≈_ = _≡_ ; _∙_ = _+_ ; ε = 0#
    ; isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = isEquivalence ; ∙-cong = λ { refl refl → refl } }
          ; assoc = +-assoc }
        ; identity = +-identityˡ , +-identityʳ }
      ; comm = +-comm } }
    where open import Data.Product.Base using (_,_)

  +-monoʳ-≤ : ∀ x {y z} → y ≤ z → (x + y) ≤ (x + z)
  +-monoʳ-≤ x h = +-mono-≤ ≤-refl h

  +-monoˡ-≤ : ∀ z {x y} → x ≤ y → (x + z) ≤ (y + z)
  +-monoˡ-≤ z h = +-mono-≤ h ≤-refl

  -- Cancelling k on the right of an inequality.
  cancelʳ : ∀ {x y k} → (x + k) ≤ (y + k) → x ≤ y
  cancelʳ {x} {y} {k} h = ≤-trans (≤-reflexive (sym (back x)))
    (≤-trans (+-monoˡ-≤ (- k) h) (≤-reflexive (back y)))
    where
    back : ∀ a → (a + k) + - k ≡ a
    back a = trans (+-assoc a k (- k))
      (trans (cong (a +_) (+-inverseʳ k)) (+-identityʳ a))

  -- w = (w − δ) + δ.
  split-excess : ∀ w δ → w ≡ (w - δ) + δ
  split-excess w δ = sym (trans (+-assoc w (- δ) δ)
    (trans (cong (w +_) (trans (+-comm (- δ) δ) (+-inverseʳ δ))) (+-identityʳ w)))

-- The rationals.
ℚ-group : OrderedAbelianGroup _ _
ℚ-group = record
  { Carrier = R.ℚ ; _≤_ = R._≤_ ; _+_ = R._+_ ; 0# = R.0ℚ ; -_ = R.-_
  ; +-assoc = Q.+-assoc ; +-comm = Q.+-comm ; +-identityˡ = Q.+-identityˡ
  ; +-inverseʳ = Q.+-inverseʳ ; ≤-reflexive = Q.≤-reflexive
  ; ≤-trans = Q.≤-trans ; ≤-antisym = Q.≤-antisym ; +-mono-≤ = Q.+-mono-≤ }

-- A rational scaling of the carrier: the blend coefficients of
-- Arithmetic.ConvexSplit act on lengths. Only distributivity over the
-- sum of coefficients and the unit are needed for segment equalities.
record Scaling (G : OrderedAbelianGroup Level.zero Level.zero) : Set where
  open OrderedAbelianGroup G
  field
    _⊙_  : R.ℚ → Carrier → Carrier
    ⊙-+  : ∀ a b x → (a R.+ b) ⊙ x ≡ (a ⊙ x) + (b ⊙ x)
    ⊙-one : ∀ x → R.1ℚ ⊙ x ≡ x

ℚ-scaling : Scaling ℚ-group
ℚ-scaling = record
  { _⊙_ = R._*_
  ; ⊙-+ = λ a b x → Q.*-distribʳ-+ x a b
  ; ⊙-one = Q.*-identityˡ }

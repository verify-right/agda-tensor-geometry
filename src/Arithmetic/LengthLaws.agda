{-# OPTIONS --safe --without-K #-}
-- Length laws on the plane with values in an ordered abelian group.
--
-- `IsLen v ℓ` says that ℓ is the length of the rational vector v. It is a
-- relation, not a function: a length need not exist (over ℚ it exists only
-- for rational-distance configurations), and the order laws stay abstract.
-- The perimeter, width and clipping theorems of this development use only
-- the laws below, so they hold for any carrier that supplies them:
--
--   * `ℚLengths` : witnesses of Arithmetic.EuclidLength (squares in ℚ);
--   * the radical modules of the arithmetic track, once their order and
--     squaring certificates are available (not constructed here).
module Arithmetic.LengthLaws where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.EuclidLength using (IsLength; norm²; triangle; length-unique)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; ℚ-group)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_; -_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using (Level; suc) renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

neg : Point → Point
neg (x , y) = - x , - y

record LengthLaws (G : OrderedAbelianGroup lzero lzero) : Set₁ where
  open OrderedAbelianGroup G
  field
    IsLen      : Point → Carrier → Set
    len-nonneg : ∀ {v a} → IsLen v a → 0# ≤ a
    len-unique : ∀ {v a b} → IsLen v a → IsLen v b → a ≡ b
    len-zero   : IsLen (0ℚ , 0ℚ) 0#
    len-neg    : ∀ {v a} → IsLen v a → IsLen (neg v) a
    -- Minkowski: ‖v + w‖ ≤ ‖v‖ + ‖w‖.
    len-triangle : ∀ {v w a b c} → IsLen v a → IsLen w b → IsLen (add v w) c →
      c ≤ a + b

-- Squares of rationals.
ℚLengths : LengthLaws ℚ-group
ℚLengths = record
  { IsLen = IsLength
  ; len-nonneg = IsLength.nonneg
  ; len-unique = length-unique
  ; len-zero = record { nonneg = Q.≤-refl ; square = refl }
  ; len-neg = λ { {x , y} A → record
      { nonneg = IsLength.nonneg A
      ; square = trans (IsLength.square A) (sq x y) } }
  ; len-triangle = triangle
  }
  where
  sq : ∀ x y → x * x +ℚ y * y ≡ (- x) * (- x) +ℚ (- y) * (- y)
  sq = solve-∀

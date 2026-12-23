{-# OPTIONS --safe --without-K #-}
-- Halving in an ordered abelian group with a rational scaling.
--
-- `Scaling` supplies distributivity in the scalar argument,
-- (a + b) ⊙ x = a ⊙ x + b ⊙ x, and 1 ⊙ x = x. Distributivity over the
-- group sum, a ⊙ (x + y) = a ⊙ x + a ⊙ y, is a separate law and is a
-- hypothesis here: the action sending every scalar to the identity map
-- satisfies the two scalar laws but not halving. Then x + x ≡ s gives
-- x ≡ (1/2) ⊙ s.
module Arithmetic.Halving where

open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling; ℚ-group; ℚ-scaling)
import Data.Rational.Base as R
import Data.Rational.Properties as Q
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module _ (G : OrderedAbelianGroup lzero lzero) (S : Scaling G) where
  open OrderedAbelianGroup G
  open Scaling S

  -- Distributivity of the action over the group sum.
  DistribOverSum : Set
  DistribOverSum = ∀ a x y → a ⊙ (x + y) ≡ (a ⊙ x) + (a ⊙ y)

  -- x = (1/2) ⊙ x + (1/2) ⊙ x.
  double-half : ∀ x → x ≡ (R.½ ⊙ x) + (R.½ ⊙ x)
  double-half x = trans (sym (⊙-one x)) (⊙-+ R.½ R.½ x)

  -- MT-halve.
  halve : DistribOverSum → ∀ {x s} → x + x ≡ s → x ≡ R.½ ⊙ s
  halve D {x} {s} eq = trans (double-half x)
    (trans (sym (D R.½ x x)) (cong (R.½ ⊙_) eq))

ℚ-distrib : DistribOverSum ℚ-group ℚ-scaling
ℚ-distrib a x y = Q.*-distribˡ-+ a x y

-- ℚ itself: scaling is multiplication, which distributes over the sum.
ℚ-halve : ∀ {x s} → x R.+ x ≡ s → x ≡ R.½ R.* s
ℚ-halve = halve ℚ-group ℚ-scaling ℚ-distrib


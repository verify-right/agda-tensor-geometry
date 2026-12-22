{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.SignSplit: the list 2, 0, −1 has no
-- negative entry before a positive one, so it splits into a nonnegative
-- block and a nonpositive block.
module Arithmetic.SignSplitExample where

open import Arithmetic.SignSplit
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _<_; _≤_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Negation.Core using (¬_)

two minusOne : ℚ
two      = (+ 2) / 1
minusOne = (-[1+ 0 ]) / 1

sample : List ℚ
sample = two ∷ 0ℚ ∷ minusOne ∷ []

private
  fromHead : ∀ {x y} → 0ℚ ≤ x → NoRise x y
  fromHead 0≤x (x<0 , _) = Q.≤⇒≯ 0≤x x<0

  fromTail : ∀ {x y} → y ≤ 0ℚ → NoRise x y
  fromTail y≤0 (_ , 0<y) = Q.≤⇒≯ y≤0 0<y

-- No negative entry is followed by a positive entry.
noRise : AllPairs NoRise sample
noRise = (fromHead (Q.nonNegative⁻¹ two) ∷ fromHead (Q.nonNegative⁻¹ two) ∷ []) ∷
         (fromTail (Q.nonPositive⁻¹ minusOne) ∷ []) ∷
         [] ∷ []

blocks : Split⁺⁻ sample
blocks = split-noRise noRise

{-# OPTIONS --safe --without-K #-}
-- Advancing the first coordinate to the positive part.
--
-- pos q is q when 0 ≤ q and 0 otherwise. That value is nonnegative, so
-- applying pos again does nothing: pos (pos q) ≡ pos q.
--
-- A step stores a pair (x , y) together with the second coordinate y'
-- of the next pair. The old list is the pairs (x , y). The next list
-- replaces each first coordinate by pos (x + y). The positive-part
-- square depends only on the first coordinate, and idempotence gives
--
--   base (next s) ≡ grow (old s).
--
-- The coordinate y' does not appear in either square. This equates one
-- advance with the previous growth. It is not an n-step bound.

module Arithmetic.PositiveAdvance where

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
open import Data.Rational.Properties using (_≤?_; ≤-refl)
open import Arithmetic.PositivePartSquare using (pos; pos-yes)
open import Arithmetic.PositiveIncrement using (base; grow; base-at; grow-at)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)

-- The same comparison that defines pos. The yes branch is that witness.
-- The no branch is 0 ≤ 0.
pos-nonneg : ∀ q → 0ℚ ≤ pos q
pos-nonneg q with 0ℚ ≤? q
... | yes 0≤q = 0≤q
... | no  _   = ≤-refl

-- pos q is already nonnegative, so pos-yes returns the identity.
pos-idem : ∀ q → pos (pos q) ≡ pos q
pos-idem q = pos-yes (pos-nonneg q)

-- One stored pair and the second coordinate that follows it.
data Steps : Set where
  []   : Steps
  step : ℚ → ℚ → ℚ → Steps → Steps

old : Steps → List (ℚ × ℚ)
old []              = []
old (step x y y' s) = (x , y) ∷ old s

next : Steps → List (ℚ × ℚ)
next []              = []
next (step x y y' s) = (pos (x + y) , y') ∷ next s

-- base-at of the advanced pair is pos (pos (x + y)) squared, and
-- grow-at of the old pair is pos (x + y) squared. Idempotence twice
-- identifies those squares; the tail is the inductive hypothesis.
advance-base : ∀ s → base (next s) ≡ grow (old s)
advance-base []              = refl
advance-base (step x y y' s) =
  cong₂ _+_ (cell x y) (advance-base s)
  where
  cell : ∀ x y → base-at (pos (x + y) , y') ≡ grow-at (x , y)
  cell x y = cong₂ _*_ (pos-idem (x + y)) (pos-idem (x + y))

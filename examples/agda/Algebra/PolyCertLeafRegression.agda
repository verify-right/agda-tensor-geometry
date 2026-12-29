{-# OPTIONS --safe --without-K #-}
-- At (X, Y) = (1, 4) one has X ≥ 1, Y ≥ 1 and X + Y ≥ 5, and
-- U = (X + 1)(Y + 1) equals V = 10.  The strict inequality U < V fails.
-- Equality at a point of the region is not a catalyst.
--
-- The second statement is the univariate cell rearrangement
--   (4x − x² − 5) + 4(b′ − x) + (x − a)(x + a) ≡ −(a² + 5 − 4b′).
module Algebra.PolyCertLeafRegression where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Integer.Base as ℤ using (+≤+)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _*_; _-_; -_; _≤_; _<_; _/_; *≤*)
open import Data.Rational.Properties using (≤-refl; ≤-reflexive; <-irrefl)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Relation.Nullary.Negation.Core using (¬_)

X : ℚ
X = 1ℚ

Y : ℚ
Y = ℤ.+ 4 / 1

V : ℚ
V = ℤ.+ 10 / 1

-- U = (X + 1)(Y + 1).  At this point it is 2 · 5.
U : ℚ
U = (X + 1ℚ) * (Y + 1ℚ)

U≡V : U ≡ V
U≡V = refl

X≥1 : 1ℚ ≤ X
X≥1 = ≤-refl

Y≥1 : 1ℚ ≤ Y
Y≥1 = *≤* (+≤+ (s≤s z≤n))

sum≥5 : ℤ.+ 5 / 1 ≤ X + Y
sum≥5 = ≤-reflexive refl

-- The strict claim fails in both directions.
¬U<V : ¬ (U < V)
¬U<V = <-irrefl U≡V

¬V<U : ¬ (V < U)
¬V<U = <-irrefl (sym U≡V)

-- Positive constants stay on the left of the rearranged cell.  No division.
four five : ℚ
four = ℤ.+ 4 / 1
five = ℤ.+ 5 / 1

cell : ∀ x a b′ →
       (four * x - x * x - five) + four * (b′ - x) + (x - a) * (x + a)
         ≡ - (a * a + five - four * b′)
cell = solve-∀

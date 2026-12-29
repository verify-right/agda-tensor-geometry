{-# OPTIONS --safe --without-K #-}
-- For a nonnegative rational p, the remainder p − ι ⌊p⌋ lies in [0, 1).
--
-- ⌊p⌋ is `Data.Rational.Base.floor` and ι : ℤ → ℚ is
-- `Arithmetic.IntegerRational.ι`. Subtraction is p − q = p + (− q).
-- `rem-nonneg` is `FloorBound.floor-below` after adding −ι ⌊p⌋ on the
-- right, and `rem-lt1` is `FloorBound.floor-gap` after the same
-- translation. Both statements keep the hypothesis 0ℚ ≤ p.
--
-- Classical counterparts: `Int.fract_nonneg` and `Int.fract_lt_one`
-- (mathlib, `Mathlib.Algebra.Order.Floor.Ring`), where the fractional
-- part on a floor ring is a − ⌊a⌋. Those two results are not restricted
-- to nonnegative arguments; the statements below are.
-- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/Ring.html
module Arithmetic.FloorRemainder where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _≤_; _<_; floor)
open import Data.Rational.Properties using (+-monoˡ-≤; +-monoˡ-<; +-inverseʳ)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.FloorBound using (floor-below; floor-gap)

private
  -- (q + 1) + (− q) ≡ 1, by associativity, commutativity and the inverse law.
  cancel-+1 : ∀ q → (q + 1ℚ) + (- q) ≡ 1ℚ
  cancel-+1 = solve-∀

-- 0ℚ ≤ p − ι ⌊p⌋.
rem-nonneg : ∀ p → 0ℚ ≤ p → 0ℚ ≤ p - ι (floor p)
rem-nonneg p 0≤p =
  subst (λ z → z ≤ p - ι (floor p)) (+-inverseʳ (ι (floor p)))
    (+-monoˡ-≤ (- ι (floor p)) (floor-below p 0≤p))

-- p − ι ⌊p⌋ < 1ℚ.
rem-lt1 : ∀ p → 0ℚ ≤ p → p - ι (floor p) < 1ℚ
rem-lt1 p 0≤p =
  subst (λ z → p - ι (floor p) < z) (cancel-+1 (ι (floor p)))
    (+-monoˡ-< (- ι (floor p)) (floor-gap p 0≤p))

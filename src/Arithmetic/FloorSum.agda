{-# OPTIONS --safe --without-K #-}
-- The sum of the absolute fractional parts of finitely many nonnegative
-- rationals is at most the length of the list.
--
-- For p : ℚ write
--
--   frac p = ∣ p − ι ⌊p⌋ ∣.
--
-- ⌊_⌋ is `Data.Rational.Base.floor` and ι : ℤ → ℚ is
-- `Arithmetic.IntegerRational.ι`. If 0ℚ ≤ p, then frac p ≤ 1ℚ: this is
-- `Data.Rational.Properties.<⇒≤` applied to `Arithmetic.FloorAbs.rem-abs`,
-- which is the strict bound ∣ p − ι ⌊p⌋ ∣ < 1ℚ. For a list ps in which
-- every entry is nonnegative,
--
--   foldr _+_ 0ℚ (map frac ps) ≤ natℚ (length ps).
--
-- Each entry is independent. The only hypothesis is its nonnegativity.
-- The empty sum is 0ℚ, and `Arithmetic.NatRational.nat-zero` makes the
-- right-hand side 0ℚ, so the bound is not strict. At a cons cell,
-- frac p ≤ 1ℚ and the inductive bound natℚ n combine by
-- `Data.Rational.Properties.+-mono-≤`. `nat-suc` and `+-comm` rewrite
-- 1ℚ + natℚ n as natℚ (suc n).
--
-- The one-term strict bound is the nonnegative case of `Int.fract_lt_one`
-- (mathlib, `Mathlib.Algebra.Order.Floor.Ring`).
-- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/Ring.html
module Arithmetic.FloorSum where

open import Data.List.Base using (List; []; _∷_; map; foldr; length)
open import Data.List.Relation.Unary.All
  using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
open import Data.Nat.Base using (suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _≤_; ∣_∣; floor)
open import Data.Rational.Properties
  using (<⇒≤; +-mono-≤; +-comm; ≤-reflexive; ≤-trans)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; module ≡-Reasoning)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.FloorAbs using (rem-abs)
open import Arithmetic.NatRational using (natℚ; nat-zero; nat-suc)

open ≡-Reasoning

-- The absolute fractional part ∣ p − ι ⌊p⌋ ∣.
frac : ℚ → ℚ
frac p = ∣ p - ι (floor p) ∣

-- For 0ℚ ≤ p, the absolute fractional part is at most one.
frac-≤1 : ∀ p → 0ℚ ≤ p → frac p ≤ 1ℚ
frac-≤1 p 0≤p = <⇒≤ (rem-abs p 0≤p)

-- Σ (map frac ps) ≤ natℚ (length ps) when every entry is nonnegative.
sum-frac : ∀ ps → All (λ q → 0ℚ ≤ q) ps →
           foldr _+_ 0ℚ (map frac ps) ≤ natℚ (length ps)
sum-frac [] []ₐ = ≤-reflexive (sym nat-zero)
sum-frac (p ∷ ps) (0≤p ∷ₐ 0≤ps) =
  ≤-trans
    (+-mono-≤ (frac-≤1 p 0≤p) (sum-frac ps 0≤ps))
    (≤-reflexive one+nat)
  where
  n = length ps
  -- nat-suc gives natℚ (suc n) ≡ natℚ n + 1ℚ, and +-comm swaps the sum.
  one+nat : 1ℚ + natℚ n ≡ natℚ (suc n)
  one+nat = begin
    1ℚ + natℚ n  ≡⟨ +-comm 1ℚ (natℚ n) ⟩
    natℚ n + 1ℚ  ≡⟨ sym (nat-suc n) ⟩
    natℚ (suc n) ∎

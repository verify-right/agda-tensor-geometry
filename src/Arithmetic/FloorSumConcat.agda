{-# OPTIONS --safe --without-K #-}
-- The absolute-fractional-part bound adds over concatenation.
--
-- For lists ps and qs of rationals, if every entry of each list is
-- nonnegative,
--
--   foldr _+_ 0ℚ (map frac (ps ++ qs))
--     ≤ natℚ (length ps) + natℚ (length qs).
--
-- frac is Arithmetic.FloorSum.frac. The argument is sum-frac on
-- ps ++ qs, Data.List.Properties.length-++, and
-- Arithmetic.NatHomo.nat-add. The nonnegativity witness for the
-- concatenated list is Data.List.Relation.Unary.All.Properties.++⁺.
-- The two lists stay independent: the entries need not sum to 1ℚ,
-- and there is no division and no redistribution of units. This is
-- not an ℓ¹ bound for a rounded composition.
module Arithmetic.FloorSumConcat where

open import Data.List.Base using (List; _++_; map; foldr; length)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _≤_)
open import Data.Rational.Properties using (≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality
  using (_≡_; cong; module ≡-Reasoning)
open import Arithmetic.NatRational using (natℚ)
open import Arithmetic.NatHomo using (nat-add)
open import Arithmetic.FloorSum using (frac; sum-frac)

open ≡-Reasoning

-- Σ frac (ps ++ qs) ≤ natℚ (length ps) + natℚ (length qs).
-- sum-frac bounds the sum by natℚ (length (ps ++ qs)). length-++
-- and nat-add replace that length by the sum of the two lengths.
sum-frac-++ : ∀ (ps qs : List ℚ) →
              All (λ q → 0ℚ ≤ q) ps →
              All (λ q → 0ℚ ≤ q) qs →
              foldr _+_ 0ℚ (map frac (ps ++ qs))
                ≤ natℚ (length ps) + natℚ (length qs)
sum-frac-++ ps qs 0≤ps 0≤qs =
  ≤-trans
    (sum-frac (ps ++ qs) (++⁺ 0≤ps 0≤qs))
    (≤-reflexive lengths)
  where
  lengths :
    natℚ (length (ps ++ qs)) ≡ natℚ (length ps) + natℚ (length qs)
  lengths = begin
    natℚ (length (ps ++ qs))
      ≡⟨ cong natℚ (length-++ ps {qs}) ⟩
    natℚ (length ps ℕ.+ length qs)
      ≡⟨ nat-add (length ps) (length qs) ⟩
    natℚ (length ps) + natℚ (length qs) ∎

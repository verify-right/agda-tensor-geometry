{-# OPTIONS --safe --without-K #-}
-- Fix p : ℚ with 0ℚ ≤ p, and let ns : List ℕ. Each product
-- natℚ n * p is nonnegative, and
--
--   foldr _+_ 0ℚ (map frac (map (λ n → natℚ n * p) ns))
--     ≤ natℚ (length ns).
--
-- frac is Arithmetic.FloorSum.frac, that is ∣q − ι ⌊q⌋∣. Each factor
-- is independent of the others: nonnegativity of natℚ n * p uses only
-- 0ℚ ≤ p and natℚ n, and the absolute fractional parts are not combined
-- before the sum. The predicate All (0ℚ ≤_) on the mapped list is built
-- by recursion on ns. The empty list is the empty All. The inequality
-- is Arithmetic.FloorSum.sum-frac on that list, transported along
-- Data.List.Properties.length-map, so the bound is natℚ (length ns).
--
-- The products are not required to sum to 1ℚ. There is no division and
-- no redistribution of leftover units. This is not a composition
-- rounding bound: one fixed nonnegative rational, and a list of natural
-- multipliers.
--
-- The one-term strict bound used by FloorSum is Int.fract_lt_one
-- (mathlib, Mathlib.Algebra.Order.Floor.Ring), as cited by
-- Arithmetic.FloorAbs. The inequality for the list is not a Mathlib
-- theorem.
-- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/Ring.html
module Arithmetic.FloorScaleList where

open import Data.List.Base using (List; []; _∷_; map; foldr; length)
open import Data.List.Properties using (length-map)
open import Data.List.Relation.Unary.All
  using (All) renaming ([] to []ₐ; _∷_ to _∷ₐ_)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_; nonNegative)
open import Data.Rational.Properties
  using (≤-trans; ≤-reflexive; *-monoˡ-≤-nonNeg; *-zeroʳ)
open import Relation.Binary.PropositionalEquality using (sym; cong)
open import Arithmetic.NatRational using (natℚ; nat-nonneg)
open import Arithmetic.FloorSum using (frac; sum-frac)

-- 0ℚ ≤ natℚ n * p. Left multiplication by natℚ n sends 0ℚ ≤ p to
-- natℚ n * 0ℚ ≤ natℚ n * p, and the left-hand side is 0ℚ. The same
-- argument is private in Arithmetic.FloorScale.
nat*p-nonneg : ∀ n p → 0ℚ ≤ p → 0ℚ ≤ natℚ n * p
nat*p-nonneg n p 0≤p =
  ≤-trans
    (≤-reflexive (sym (*-zeroʳ (natℚ n))))
    (*-monoˡ-≤-nonNeg (natℚ n) {{nonNegative (nat-nonneg n)}} 0≤p)

-- Every product natℚ n * p on ns satisfies 0ℚ ≤_.
products-nonneg : ∀ (p : ℚ) (ns : List ℕ) → 0ℚ ≤ p →
                  All (λ q → 0ℚ ≤ q) (map (λ n → natℚ n * p) ns)
products-nonneg p [] 0≤p = []ₐ
products-nonneg p (n ∷ ns) 0≤p =
  nat*p-nonneg n p 0≤p ∷ₐ products-nonneg p ns 0≤p

-- The sum of the absolute fractional parts is at most the length.
-- sum-frac gives the length of the image; length-map replaces it by
-- length ns.
scale-sum-frac : ∀ (p : ℚ) (ns : List ℕ) → 0ℚ ≤ p →
  foldr _+_ 0ℚ (map frac (map (λ n → natℚ n * p) ns)) ≤ natℚ (length ns)
scale-sum-frac p ns 0≤p =
  ≤-trans
    (sum-frac (map (λ n → natℚ n * p) ns) (products-nonneg p ns 0≤p))
    (≤-reflexive (cong natℚ (length-map (λ n → natℚ n * p) ns)))

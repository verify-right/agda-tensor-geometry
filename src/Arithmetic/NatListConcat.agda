{-# OPTIONS --safe --without-K #-}
-- The cast of a concatenated natural sum splits.
--
-- For xs ys : List ℕ,
--
--   natℚ (foldr _+_ 0 (xs ++ ys))
--     ≡ natℚ (foldr _+_ 0 xs) + natℚ (foldr _+_ 0 ys).
--
-- This is nat-add applied to the split of a list sum. The empty
-- left list is the left identity of addition on ℚ after nat-zero.
-- There is no sign hypothesis.

module Arithmetic.NatListConcat where

open import Arithmetic.NatHomo using (nat-add)
open import Arithmetic.NatRational using (natℚ)
open import Data.List.Base using (List; _++_; foldr)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.ListAction.Properties using (sum-++)
open import Data.Rational.Base using (_+_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; cong; module ≡-Reasoning)

open ≡-Reasoning

-- nat-add applied to the split of a list sum.
nat-concat : ∀ (xs ys : List ℕ) →
             natℚ (foldr ℕ._+_ 0 (xs ++ ys))
               ≡ natℚ (foldr ℕ._+_ 0 xs) + natℚ (foldr ℕ._+_ 0 ys)
nat-concat xs ys = begin
  natℚ (foldr ℕ._+_ 0 (xs ++ ys))
    ≡⟨ cong natℚ (sum-++ xs ys) ⟩
  natℚ (foldr ℕ._+_ 0 xs ℕ.+ foldr ℕ._+_ 0 ys)
    ≡⟨ nat-add (foldr ℕ._+_ 0 xs) (foldr ℕ._+_ 0 ys) ⟩
  natℚ (foldr ℕ._+_ 0 xs) + natℚ (foldr ℕ._+_ 0 ys) ∎

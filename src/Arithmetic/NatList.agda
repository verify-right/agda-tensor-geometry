{-# OPTIONS --safe --without-K #-}
-- natℚ preserves the sum of a list of natural numbers.
--
-- For ns : List ℕ,
--
--   foldr _+_ 0ℚ (map natℚ ns) ≡ natℚ (foldr _+_ 0 ns).
--
-- This is the list form of Arithmetic.NatHomo.nat-add. The empty
-- sum is Arithmetic.NatRational.nat-zero: both sides are 0ℚ. At a
-- cons cell, congruence applies the hypothesis to the tail, and
-- nat-add combines the head with that sum. There is no sign
-- hypothesis. The identity is for addition, not multiplication.

module Arithmetic.NatList where

open import Arithmetic.NatHomo using (nat-add)
open import Arithmetic.NatRational using (natℚ; nat-zero)
open import Data.List.Base using (List; []; _∷_; foldr; map)
open import Data.Nat.Base as ℕ using (ℕ; zero)
open import Data.Rational.Base using (0ℚ; _+_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; cong; module ≡-Reasoning)

open ≡-Reasoning

-- The rational sum of the images is the image of the natural sum.
sum-hom : ∀ (ns : List ℕ) →
          foldr _+_ 0ℚ (map natℚ ns) ≡ natℚ (foldr ℕ._+_ zero ns)
sum-hom [] = sym nat-zero
sum-hom (m ∷ ns) = begin
  foldr _+_ 0ℚ (map natℚ (m ∷ ns))          ≡⟨⟩
  natℚ m + foldr _+_ 0ℚ (map natℚ ns)       ≡⟨ cong (natℚ m +_) (sum-hom ns) ⟩
  natℚ m + natℚ (foldr ℕ._+_ zero ns)       ≡⟨ sym (nat-add m (foldr ℕ._+_ zero ns)) ⟩
  natℚ (m ℕ.+ foldr ℕ._+_ zero ns)          ≡⟨⟩
  natℚ (foldr ℕ._+_ zero (m ∷ ns))          ∎

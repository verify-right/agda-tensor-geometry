{-# OPTIONS --safe --without-K #-}
-- natℚ preserves the product of a list of natural numbers.
--
-- For ns : List ℕ,
--
--   foldr _*_ 1ℚ (map natℚ ns) ≡ natℚ (foldr _*_ 1 ns).
--
-- This is the list form of Arithmetic.NatHomo.nat-mul. The empty
-- product is the cast of 1: natℚ 1 is 1ℚ, so both sides are 1ℚ.
-- At a cons cell, congruence applies the hypothesis to the tail,
-- and nat-mul combines the head with that product. There is no
-- sign hypothesis, because every factor is a natural cast.

module Arithmetic.NatProduct where

open import Arithmetic.NatHomo using (nat-mul)
open import Arithmetic.NatRational using (natℚ)
open import Data.List.Base using (List; []; _∷_; foldr; map)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Rational.Base using (1ℚ; _*_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; module ≡-Reasoning)

open ≡-Reasoning

-- The rational product of the images is the image of the natural product.
product-hom : ∀ (ns : List ℕ) →
              foldr _*_ 1ℚ (map natℚ ns) ≡ natℚ (foldr ℕ._*_ 1 ns)
product-hom [] = refl
product-hom (m ∷ ns) = begin
  foldr _*_ 1ℚ (map natℚ (m ∷ ns))     ≡⟨⟩
  natℚ m * foldr _*_ 1ℚ (map natℚ ns)  ≡⟨ cong (natℚ m *_) (product-hom ns) ⟩
  natℚ m * natℚ (foldr ℕ._*_ 1 ns)     ≡⟨ sym (nat-mul m (foldr ℕ._*_ 1 ns)) ⟩
  natℚ (m ℕ.* foldr ℕ._*_ 1 ns)        ≡⟨⟩
  natℚ (foldr ℕ._*_ 1 (m ∷ ns))        ∎

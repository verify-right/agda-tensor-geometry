{-# OPTIONS --safe --without-K #-}
-- The sum of n copies of a rational is its natural multiple.
--
-- replicate n c is the list of n copies of c, and foldr _+_ 0ℚ adds
-- those copies from the right. The sum equals natℚ n * c.
--
-- At zero the list is empty, so the sum is 0ℚ. natℚ 0 is 0ℚ, and
-- multiplication on the left by 0ℚ absorbs
-- (Data.Rational.Properties.*-zeroˡ). At a successor the sum is c
-- plus the sum of the tail. The inductive hypothesis replaces the
-- tail by natℚ n * c, and Arithmetic.NatRational.scale-suc rewrites
-- c + natℚ n * c as natℚ (suc n) * c. The argument c may have either
-- sign.
--
-- For a monoid, Algebra.Properties.Monoid.Sum.sum-replicate states the
-- same fact for a vector of n copies: their sum is the monoid multiple
-- n × c. The identity here is the list fold of addition on ℚ, with
-- that multiple written as multiplication by the cast natℚ.

module Arithmetic.NatSum where

open import Arithmetic.NatRational using (natℚ; scale-suc)
open import Data.List.Base using (foldr; replicate)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
open import Data.Rational.Properties using (*-zeroˡ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; cong; module ≡-Reasoning)

open ≡-Reasoning

-- The sum of n copies of c is natℚ n * c.
replicate-sum : ∀ (n : ℕ) (c : ℚ) →
                foldr _+_ 0ℚ (replicate n c) ≡ natℚ n * c
replicate-sum zero c = sym (*-zeroˡ c)
replicate-sum (suc n) c = begin
  foldr _+_ 0ℚ (replicate (suc n) c) ≡⟨⟩
  c + foldr _+_ 0ℚ (replicate n c)   ≡⟨ cong (c +_) (replicate-sum n c) ⟩
  c + natℚ n * c                     ≡⟨ scale-suc n c ⟩
  natℚ (suc n) * c                   ∎

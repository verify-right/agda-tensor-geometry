{-# OPTIONS --safe --without-K #-}
-- n advances cost one natural multiple of B².
--
-- PositiveRun.run-le, for 0 ≤ B and a run r of n advances from s, gives
--
--   value r ≤ base (old s) + natℚ n * (natℚ (length (old s)) * (B * B)).
--
-- The coefficient is a product of two casts. Arithmetic.NatHomo.nat-mul
-- identifies that product with the cast of n * length (old s), and
-- associativity of multiplication on ℚ (Data.Rational.Properties.*-assoc)
-- moves B * B to the right of the product. The two equations rewrite
-- the bound to
--
--   value r ≤ base (old s) + natℚ (n * length (old s)) * (B * B).
--
-- This is run-le composed with nat-mul. InBound on the second
-- coordinates and the nonpositive cross sum stay required: both are
-- hypotheses of each advance stored in the run, and neither is removed.

module Arithmetic.PositiveRunCount where

open import Data.List.Base using (length)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
open import Data.Rational.Properties using (*-assoc; ≤-reflexive; ≤-trans)
open import Arithmetic.PositiveAdvance using (old)
open import Arithmetic.PositiveIncrement using (base)
open import Arithmetic.PositiveRun using (Run; value; run-le)
open import Arithmetic.NatHomo using (nat-mul)
open import Arithmetic.NatRational using (natℚ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; cong; module ≡-Reasoning)

open ≡-Reasoning

-- n advances raise the square by at most natℚ (n * length) copies of B².
run-count : ∀ {B s n} → 0ℚ ≤ B → (r : Run B s n) →
            value r ≤ base (old s) + natℚ (n ℕ.* length (old s)) * (B * B)
run-count {B} {s} {n} 0≤B r =
  ≤-trans (run-le 0≤B r) (≤-reflexive (cong (base (old s) +_) coeff))
  where
  coeff : natℚ n * (natℚ (length (old s)) * (B * B))
            ≡ natℚ (n ℕ.* length (old s)) * (B * B)
  coeff = begin
    natℚ n * (natℚ (length (old s)) * (B * B))
      ≡⟨ sym (*-assoc (natℚ n) (natℚ (length (old s))) (B * B)) ⟩
    (natℚ n * natℚ (length (old s))) * (B * B)
      ≡⟨ cong (_* (B * B)) (sym (nat-mul n (length (old s)))) ⟩
    natℚ (n ℕ.* length (old s)) * (B * B) ∎

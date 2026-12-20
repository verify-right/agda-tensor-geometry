{-# OPTIONS --safe --without-K #-}
-- Abel summation (summation by parts) for integer prefix values, with no
-- monotonicity or sign hypothesis.
--
-- For E, g : ℕ → ℤ with E 0 ≡ 0,
--   Σ_{j<n} g j · (E (j+1) − E j) ≡ g n · E n + Σ_{j<n} (g j − g (j+1)) · E (j+1).
--
-- This is the unconditional, purely algebraic half of the classical discrete
-- Abel summation identity (cf. T. Apostol, "Mathematical Analysis", 2nd ed.,
-- Thm. 8.27, https://archive.org/details/mathematicalanal0000apos, and the
-- discrete form at https://en.wikipedia.org/wiki/Abel%27s_summation_formula):
-- the monotonicity hypothesis on g and the sign hypothesis on E used in
-- `Finite.Abel.abel` are only needed to turn the identity into an inequality;
-- the identity itself holds for arbitrary E, g once E 0 ≡ 0.
--
-- The proof reuses `Finite.Abel.P-step`, a telescoping ring identity, without
-- re-deriving Abel summation from scratch: it shows by induction on n that the
-- running correction `Finite.Abel.P g E n` already equals the right-hand sum,
-- and converts the defining equation of `P` into the stated identity.
module Arithmetic.ProjectionAbel where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; _+_; _*_; _-_; 0ℤ)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ using (sumZ)
open import Finite.Abel using (P; P-step)

module _ (g E : ℕ → ℤ) (E0 : E 0 ≡ 0ℤ) where

  -- The summand on the right of the Abel-summation identity.
  h : ℕ → ℤ
  h j = (g j - g (suc j)) * E (suc j)

  -- The running correction `P g E n` is exactly the partial sum of `h`: this
  -- is the telescoping step, composed along n using `P-step`.
  P≡sumZ-h : ∀ n → P g E n ≡ sumZ n h
  P≡sumZ-h zero = PE.trans (PE.cong (λ t → 0ℤ - g 0 * t) E0) (z (g 0))
    where z : ∀ a → 0ℤ - a * 0ℤ ≡ 0ℤ
          z = solve-∀
  P≡sumZ-h (suc k) = PE.trans (P-step g E k) (PE.cong (_+ h k) (P≡sumZ-h k))

  -- s − a ≡ c  implies  s ≡ a + c, the ring step converting the defining
  -- equation of `P` into the Abel-summation identity.
  private
    convert : ∀ a b c → a - b ≡ c → a ≡ b + c
    convert a b c eq = PE.trans (r a b) (PE.cong (b +_) eq)
      where r : ∀ a b → a ≡ b + (a - b)
            r = solve-∀

  -- Abel summation: no monotonicity or sign hypothesis is needed.
  projection-abel : ∀ n →
    sumZ n (λ j → g j * (E (suc j) - E j)) ≡ g n * E n + sumZ n h
  projection-abel n = convert (sumZ n (λ j → g j * (E (suc j) - E j))) (g n * E n) (sumZ n h)
                               (P≡sumZ-h n)

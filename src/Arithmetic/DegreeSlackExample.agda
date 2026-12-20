{-# OPTIONS --safe --without-K #-}
-- The binomial bracket for t = 3 (Q = 10, R = C(10,2) = 45, R₊ = C(10,3) = 120,
-- R₋ = C(10,1) = 10, from `Arithmetic.DegreeBracketExample.three`), transferred
-- to s = 10/3. Since t/2 = 3/2 ≤ 10/3 ≤ 6 = 2t, the slack hypothesis holds,
-- and `slack-bracket` gives factor-eight bounds relating R₊/R and R/R₋ to s
-- and 1/s instead of t and 1/t.
module Arithmetic.DegreeSlackExample where

open import Data.Nat.Base using (ℕ; _≤_; _*_)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.DegreeBracket using (binomial-bracket)
open import Arithmetic.DegreeBracketExample using (three)
open import Arithmetic.DegreeSlack

private
  le : ∀ m n → _ → m ≤ n
  le = ≤ᵇ⇒≤

-- t/2 ≤ s ≤ 2t for t = 3/1, s = 10/3, cross-multiplied.
s=10/3 : Slack 3 1 10 3
s=10/3 = slack (le 9 20 _) (le 10 18 _)

bracket-at-s : SlackBracket three (binomial-bracket three) s=10/3
bracket-at-s = slack-bracket three (binomial-bracket three) s=10/3

-- The four transferred bounds, evaluated: R₊ = 120, R = 45, R₋ = 10, d = 3, c = 10.
R₊≤8sR-eval : (120 * 3 ≤ 8 * (45 * 10))
R₊≤8sR-eval = SlackBracket.R₊≤8sR bracket-at-s

sR≤8R₊-eval : (45 * 10 ≤ 8 * (120 * 3))
sR≤8R₊-eval = SlackBracket.sR≤8R₊ bracket-at-s

R₋≤8R/s-eval : (10 * 10 ≤ 8 * (45 * 3))
R₋≤8R/s-eval = SlackBracket.R₋≤8R/s bracket-at-s

R/s≤8R₋-eval : (45 * 3 ≤ 8 * (10 * 10))
R/s≤8R₋-eval = SlackBracket.R/s≤8R₋ bracket-at-s

{-# OPTIONS --safe --without-K #-}
-- Degree choice for Q = 10. The adjacent ratios ρ(ℓ) = (10 − ℓ)/(ℓ + 1) are
-- 10, 9/2, 8/3, 7/4, 6/5, 5/6, 4/7, 3/8, 2/9, 1/10 for ℓ = 0, …, 9.
--
--   t = 10    gives ℓ = 1:  9/2 ≤ 10 ≤ 10,
--   t = 3     gives ℓ = 2:  8/3 ≤ 3 ≤ 9/2,
--   t = 1     gives ℓ = 5:  5/6 ≤ 1 ≤ 6/5 (the middle degree),
--   t = 1/10  gives ℓ = 9:  1/10 ≤ 1/10 ≤ 2/9.
--
-- For t = 3 the binomials are R = C(10,2) = 45, R₊ = C(10,3) = 120 and
-- R₋ = C(10,1) = 10, so R₊/R = 8/3 and R/R₋ = 9/2.
module Arithmetic.DegreeBracketExample where

open import Data.Nat.Base using (ℕ; _≤_; _*_)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.DegreeBracket

private
  le : ∀ m n → _ → m ≤ n
  le = ≤ᵇ⇒≤

degree : ∀ a b → b ≤ 10 * a → a ≤ 10 * b → ℕ
degree a b hb ha = Bracket.ℓ (degree-bracket (le 2 10 _) hb ha)

t=10 : degree 10 1 (le 1 100 _) (le 10 10 _) ≡ 1
t=10 = refl

t=3 : degree 3 1 (le 1 30 _) (le 3 10 _) ≡ 2
t=3 = refl

t=1 : degree 1 1 (le 1 10 _) (le 1 10 _) ≡ 5
t=1 = refl

t=1/10 : degree 1 10 (le 10 10 _) (le 1 100 _) ≡ 9
t=1/10 = refl

-- The binomial bracket for t = 3, evaluated.
three : Bracket 10 3 1
three = degree-bracket (le 2 10 _) (le 1 30 _) (le 3 10 _)

three-binomials : _≡_ {A = ℕ × ℕ × ℕ} (R three , R₊ three , R₋ three) (45 , 120 , 10)
three-binomials = refl

three-bracket : BinomialBracket three
three-bracket = binomial-bracket three

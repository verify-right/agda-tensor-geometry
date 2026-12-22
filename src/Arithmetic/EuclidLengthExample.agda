{-# OPTIONS --safe --without-K #-}
-- The 3-4-5 triangle, and the point (9/5, 12/5) that splits its hypotenuse
-- 3 : 2. The witnesses are rational because the distances are.
module Arithmetic.EuclidLengthExample where

open import Arithmetic.ConvexSplit using (Point; Split; split; module Blend; diff; add)
open import Arithmetic.EuclidLength
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_; _/_; NonNegative)
import Data.Rational.Properties as Q
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

nat : ℕ → ℚ
nat n = (+ n) / 1

nonneg-nat : ∀ n → {{_ : NonNegative (nat n)}} → 0ℚ ≤ nat n
nonneg-nat n = Q.nonNegative⁻¹ (nat n)

len : ∀ v (l : ℚ) → 0ℚ ≤ l → l * l ≡ norm² v → IsLength v l
len v l h eq = record { nonneg = h ; square = eq }

-- Legs (3,0) and (0,4), hypotenuse (3,4): 5 ≤ 3 + 4.
leg₁ leg₂ : Point
leg₁ = nat 3 , nat 0
leg₂ = nat 0 , nat 4

triangle-345 : nat 5 ≤ nat 3 + nat 4
triangle-345 = triangle
  (len leg₁ (nat 3) (nonneg-nat 3) refl)
  (len leg₂ (nat 4) (nonneg-nat 4) refl)
  (len (add leg₁ leg₂) (nat 5) (nonneg-nat 5) refl)

-- The blend 2/5 · p + 3/5 · q of p = (0,0), q = (3,4) is (9/5, 12/5).
p q : Point
p = nat 0 , nat 0
q = nat 3 , nat 4

s : Split (nat 2) (nat 3)
s = split (nat 2) (nat 3) (nonneg-nat 2) (nonneg-nat 3)

-- Lengths 3 and 2 of the two parts add up to the length 5 of the whole.
parts : nat 3 + nat 2 ≡ nat 5
parts = segment-lengths s p q
  (len (diff p q) (nat 5) (nonneg-nat 5) refl)
  (len (diff p (Blend.mix s p q)) (nat 3) (nonneg-nat 3) refl)
  (len (diff (Blend.mix s p q) q) (nat 2) (nonneg-nat 2) refl)

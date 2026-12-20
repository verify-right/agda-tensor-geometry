{-# OPTIONS --safe --without-K #-}
-- Three copies of a single-leg weight Φ with values 0, 1, 0. The leg weight making up Φ can carry
-- either sign (e.g. Φ = φ₁ + φ₂ with φ₁ = +3, φ₂ = −3 on the middle copy's placement), yet the
-- combinatorial statement only ever sees the per-copy total Φ, assumed nonnegative.
module Arithmetic.LevelIndicatorExample where

open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Nat.Base using (z≤n)
open import Data.Integer.Base using (ℤ; +_; _≤_; +≤+)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.LevelIndicator using (sumℤ; level0-pow⇒levels0; levels0⇒level0-pow)

data Leg : Set where
  a b c : Leg

Φ : Leg → ℤ
Φ a = + 0
Φ b = + 1
Φ c = + 0

Φ-nonneg : ∀ v → + 0 ≤ Φ v
Φ-nonneg a = +≤+ z≤n
Φ-nonneg b = +≤+ z≤n
Φ-nonneg c = +≤+ z≤n

-- The copy placed at the middle leg has nonzero total weight, so the 3-copy total is nonzero too.
x : Fin 3 → Leg
x fz             = a
x (fs fz)        = b
x (fs (fs fz))   = c

-- The total over the three copies is Φ a + (Φ b + (Φ c + 0)) = 0 + 1 + 0 = 1 ≠ 0.
total≡1 : sumℤ (λ i → Φ (x i)) ≡ + 1
total≡1 = refl

-- Replacing the middle copy by `a` (zero weight) makes the whole power's total zero again, and
-- `level0-pow⇒levels0` / `levels0⇒level0-pow` recover that this happens exactly copy by copy.
y : Fin 3 → Leg
y fz             = a
y (fs fz)        = a
y (fs (fs fz))   = c

total-y≡0 : sumℤ (λ i → Φ (y i)) ≡ + 0
total-y≡0 = refl

levels-of-y : ∀ i → Φ (y i) ≡ + 0
levels-of-y = level0-pow⇒levels0 Φ Φ-nonneg y total-y≡0

total-y≡0′ : sumℤ (λ i → Φ (y i)) ≡ + 0
total-y≡0′ = levels0⇒level0-pow Φ y levels-of-y

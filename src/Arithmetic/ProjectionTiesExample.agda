{-# OPTIONS --safe --without-K #-}
-- Ties checked by evaluation: g has a plateau at j = 0 (g 0 = g 1 = 2), a
-- strict drop at j = 1 (g 1 = 2 > g 2 = 1), and a further plateau for j ≥ 2
-- (g j = 1). E and E′ disagree at index 1 (inside the first plateau) but
-- agree at index 2 (just after the strict drop) and at index 3 (the final
-- prefix n = 3):
--
--   Σ_{j<3} g j · (E (j+1) − E j)  = 2·5  + 2·5   + 1·10 = 30
--   Σ_{j<3} g j · (E′(j+1) − E′ j) = 2·100 + 2·(−90) + 1·10 = 30
--
-- Both sums reduce to 30 even though E 1 = 5 ≠ 100 = E′ 1.
module Arithmetic.ProjectionTiesExample where

open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; +≤+) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (<-irrefl)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Finite.SumZ using (sumZ)
open import Arithmetic.ProjectionTies using (projection-ties)

g : ℕ → ℤ
g zero = + 2
g (suc zero) = + 2
g (suc (suc _)) = + 1

E E′ : ℕ → ℤ
E zero = 0ℤ
E (suc zero) = + 5
E (suc (suc zero)) = + 10
E (suc (suc (suc zero))) = + 20
E (suc (suc (suc (suc n)))) = + 20

E′ zero = 0ℤ
E′ (suc zero) = + 100
E′ (suc (suc zero)) = + 10
E′ (suc (suc (suc zero))) = + 20
E′ (suc (suc (suc (suc n)))) = + 20

E0 : E 0 ≡ 0ℤ
E0 = refl

E′0 : E′ 0 ≡ 0ℤ
E′0 = refl

desc : ∀ j → g (suc j) ≤ᶻ g j
desc zero = +≤+ (s≤s (s≤s z≤n))
desc (suc zero) = +≤+ (s≤s z≤n)
desc (suc (suc j)) = +≤+ (s≤s z≤n)

-- Agreement at the only strict drop below n = 3, which occurs at j = 1.
dropEq : ∀ j → j <ₙ 3 → g (suc j) <ᶻ g j → E (suc j) ≡ E′ (suc j)
dropEq zero _ drop = ⊥-elim (<-irrefl refl drop)
dropEq (suc zero) _ _ = refl
dropEq (suc (suc j)) _ drop = ⊥-elim (<-irrefl refl drop)

thirty : ℤ
thirty = + 30

_ : sumZ 3 (λ j → g j * (E (suc j) - E j)) ≡ thirty
_ = refl

_ : sumZ 3 (λ j → g j * (E′ (suc j) - E′ j)) ≡ thirty
_ = refl

-- The general theorem, instantiated at n = 3, witnesses the same identity:
-- E and E′ disagree at index 1 (a tie of g), yet the weighted sums agree.
_ : sumZ 3 (λ j → g j * (E (suc j) - E j)) ≡ sumZ 3 (λ j → g j * (E′ (suc j) - E′ j))
_ = projection-ties g E E′ E0 E′0 desc 3 dropEq refl

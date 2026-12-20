{-# OPTIONS --safe --without-K #-}
-- Abel summation checked by evaluation: E j = j², g j = j, n = 3.
--
--   Σ_{j<3} j·((j+1)² − j²) = 0·1 + 1·3 + 2·5 = 13,
--   g 3 · E 3 + Σ_{j<3} (j − (j+1))·(j+1)² = 3·9 + (−1·1 − 1·4 − 1·9) = 27 − 14 = 13.
module Arithmetic.ProjectionAbelExample where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Finite.SumZ using (sumZ)
open import Arithmetic.ProjectionAbel using (projection-abel; h)

g : ℕ → ℤ
g j = + j

E : ℕ → ℤ
E j = (+ j) * (+ j)

E0 : E 0 ≡ 0ℤ
E0 = refl

thirteen : ℤ
thirteen = + 13

-- Both sides of the identity evaluate to 13 at n = 3.
_ : sumZ 3 (λ j → g j * (E (suc j) - E j)) ≡ thirteen
_ = refl

_ : g 3 * E 3 + sumZ 3 (h g E E0) ≡ thirteen
_ = refl

-- The general identity, instantiated at n = 3, witnesses that both reduce to
-- the same closed computation.
_ : sumZ 3 (λ j → g j * (E (suc j) - E j)) ≡ g 3 * E 3 + sumZ 3 (h g E E0)
_ = projection-abel g E E0 3

{-# OPTIONS --safe --without-K #-}
module Arithmetic.ExteriorScoreExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s; _<_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _≤_; _*_; +≤+; -≤+)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.ExteriorScore using (score; score-+; score-bound-uniform)

-- Three channels, scores (+1, −2, +3), degree vectors k = (2,1,0) and l = (0,1,4).
t : ℕ → ℤ
t 0 = + 1
t 1 = - (+ 2)
t _ = + 3

k l : ℕ → ℕ
k 0 = 2
k 1 = 1
k _ = 0

l 0 = 0
l 1 = 1
l _ = 4

-- score 3 t k = 1·2 + (−2)·1 + 3·0 = 0.
_ : score 3 t k ≡ + 0
_ = refl

-- score 3 t l = 1·0 + (−2)·1 + 3·4 = 10.
_ : score 3 t l ≡ + 10
_ = refl

-- Additivity holds for this instance by computation: score 3 t (k+l) (= 1·2+(−2)·2+3·4 = 10) is
-- exactly score 3 t k + score 3 t l (= 0+10 = 10). `score-+` proves this for every n,t,k,l.
_ : score 3 t (λ i → ℕ._+_ (k i) (l i)) ≡ score 3 t k + score 3 t l
_ = score-+ 3 t k l

-- Every t i ≤ +3 for i < 3; the uniform degree vector k i = 2 then has total 2·3 = 6, and
-- `score-bound-uniform` gives score 3 t (λ _ → 2) ≤ 3·(2·3) = 18. (The actual score,
-- 1·2 + (−2)·2 + 3·2 = 4, is well under this bound.)
bd : (i : ℕ) → i < 3 → t i ≤ + 3
bd zero          _ = +≤+ (s≤s z≤n)
bd (suc zero)    _ = -≤+
bd (suc (suc _)) _ = +≤+ ≤-refl

uniformBound : score 3 t (λ _ → 2) ≤ + 3 * (+ 2 * + 3)
uniformBound = score-bound-uniform 3 t (+ 3) 2 bd

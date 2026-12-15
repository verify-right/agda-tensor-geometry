{-# OPTIONS --safe --without-K #-}
-- Opposition on a 2×2 diagonal table m = [[1,0],[0,1]]: grades a = (1, −1), b = (−1, 1) are opposed (defect 0);
-- b′ = (−1, 0) is not (defect 1 at cell (1,1): m = 1, a + b′ = −1).
module Lattice.OppositionExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.Opposition

m : ℕ → ℕ → ℕ
m 0 0 = 1
m 1 1 = 1
m _ _ = 0

a b b′ : ℕ → ℤ
a 0 = + 1
a _ = -[1+ 0 ]
b 0 = -[1+ 0 ]
b _ = + 1
b′ 0 = -[1+ 0 ]
b′ _ = + 0

opposed-defect : defectℕ 2 2 m a b ≡ 0
opposed-defect = refl

nonopposed-defect : defectℕ 2 2 m a b′ ≡ 1
nonopposed-defect = refl

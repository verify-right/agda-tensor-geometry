{-# OPTIONS --safe --without-K #-}
-- The costs 7, 1, 4 have sum 12 and mean 4. With u = 4 and v = 1 the
-- hypothesis 1 · 12 ≤ 3 · 4 is tight. `argmin` returns index 1 (cost 1),
-- and 1 · 1 ≤ 4. Index 2 (cost 4) also satisfies the bound; index 0
-- (cost 7) does not.
module Arithmetic.MeanBlockExample where

open import Data.Nat.Base using (ℕ; _*_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-refl; +-0-commutativeMonoid)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using ([]; _∷_; lookup)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum)
open import Arithmetic.MeanBlock

costs : Fin 3 → ℕ
costs = lookup (7 ∷ 1 ∷ 4 ∷ [])

total : sum costs ≡ 12
total = refl

tight : 1 * sum costs ≤ 3 * 4
tight = ≤-refl

returned : proj₁ (mean-index costs 4 1 tight) ≡ suc zero
returned = refl

bound : 1 * costs (suc zero) ≤ 4
bound = mean-block costs 4 1 tight

first-fails : ¬ (1 * costs zero ≤ 4)
first-fails (s≤s (s≤s (s≤s (s≤s ()))))

-- On a tie the scan keeps the earlier index.
tie : argmin (lookup (3 ∷ 1 ∷ 1 ∷ [])) ≡ suc zero
tie = refl

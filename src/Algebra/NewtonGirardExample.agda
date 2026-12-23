{-# OPTIONS --safe --without-K #-}
-- Newton–Girard over ℤ for the roots 1, 2, 3.
module Algebra.NewtonGirardExample where

open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base using (ℤ; +_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using (List; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.NewtonGirard +-*-commutativeRing

xs : List ℤ
xs = + 1 ∷ + 2 ∷ + 3 ∷ []

-- e = (1, 6, 11, 6),  p = (3, 6, 14, 36).
e-values : (e xs 0 ≡ + 1) × (e xs 1 ≡ + 6) × (e xs 2 ≡ + 11) × (e xs 3 ≡ + 6)
e-values = refl , refl , refl , refl

p-values : (p xs 1 ≡ + 6) × (p xs 2 ≡ + 14) × (p xs 3 ≡ + 36)
p-values = refl , refl , refl

-- 3·e₃ = e₂ Q₀ + e₁ Q₁ + e₀ Q₂  with  Qᵢ = (−1)ⁱ p_{i+1}.
newton-3 : n# 3 * e xs 3 ≡ conv (e xs) (Q xs) 2
newton-3 = refl

-- The identity itself, instantiated.
newton-3′ : n# 3 * e xs 3 ≡ conv (e xs) (Q xs) 2
newton-3′ = newton xs 2

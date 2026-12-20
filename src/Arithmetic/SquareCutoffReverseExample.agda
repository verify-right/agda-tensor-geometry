{-# OPTIONS --safe --without-K #-}
-- Executable instances of `Arithmetic.SquareCutoffReverse.cutoff-attained⇔`.
module Arithmetic.SquareCutoffReverseExample where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _≤_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Function.Bundles using (Equivalence)

open import Arithmetic.SquareCutoffReverse using (cutoff-attained⇔)

------------------------------------------------------------------------
-- n = 0: the only tuple of labels ≤ 0 is all-zero, and E ≡ 0 ≡ 6 · 0².

_ : Equivalence.to (cutoff-attained⇔ {n = 0} z≤n z≤n z≤n z≤n refl refl) refl ≡ ((refl , refl) , (refl , refl))
_ = refl

------------------------------------------------------------------------
-- n = 1, h = g = v₁ = v₂ = k = g′ = u₁ = u₂ = 1: the diagonal terms coincide, both filter
-- identities hold (1 + 1 ≡ 1 + 1), and the square-exponent degree is exactly 6.

n1≤ : (1 ≤ 1)
n1≤ = s≤s z≤n

_ : Equivalence.from (cutoff-attained⇔ {n = 1} n1≤ n1≤ n1≤ n1≤ refl refl) ((refl , refl) , (refl , refl)) ≡ refl
_ = refl

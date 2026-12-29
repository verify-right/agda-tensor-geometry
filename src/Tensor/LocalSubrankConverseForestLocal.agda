{-# OPTIONS --safe --without-K #-}
-- `Tensor.LocalSubrankConverseForest` over ℤ₍ₚ₎, with the order dichotomy from `classify`.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Tensor.LocalSubrankConverseForestLocal (q : ℕ) (pp : Prime (suc (suc q))) where

open import Arithmetic.LocalValuation q pp
open import Arithmetic.LocalInteger using (ℤ₍ₚ₎; fromℤ)
open import Arithmetic.LocalIntegerHom (suc (suc q)) pp using (fromℤ-hom)
open import Tensor.LocalSubrankConverseForest (ℤ₍ₚ₎ (suc (suc q)) pp) uniformizer uniformizer≉0 uniformizer-nonunit
  uniformizer-domain zero? (fromℤ (suc (suc q)) pp) fromℤ-hom as Fo

module _ {m₁ m₂ k d} srcA dstA srcB dstB {bA bB} pA zA pB zB b w LA M LB where
  converse-forest-ℤ₍ₚ₎ = Fo.converse-forest {m₁} {m₂} {k} {d} srcA dstA srcB dstB {bA} {bB} pA zA pB zB b w
    (λ e → classify b (w e)) LA M LB

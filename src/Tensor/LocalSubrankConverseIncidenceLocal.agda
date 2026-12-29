{-# OPTIONS --safe --without-K #-}
-- `Tensor.LocalSubrankConverseIncidence` over ℤ₍ₚ₎, with the order dichotomy supplied by
-- `Arithmetic.LocalValuation.classify`: the converse of `local-subrank-easy` for incidence matrices has no hypothesis on w either.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Tensor.LocalSubrankConverseIncidenceLocal (q : ℕ) (pp : Prime (suc (suc q))) where

open import Arithmetic.LocalValuation q pp
open import Arithmetic.LocalInteger using (ℤ₍ₚ₎; fromℤ)
open import Arithmetic.LocalIntegerHom (suc (suc q)) pp using (fromℤ-hom)
open import Tensor.LocalSubrankConverseIncidence (ℤ₍ₚ₎ (suc (suc q)) pp) uniformizer uniformizer≉0 uniformizer-nonunit
  uniformizer-domain zero? (fromℤ (suc (suc q)) pp) fromℤ-hom as Inc

module _ {m₁ m₂ k d} srcA dstA srcB dstB b w LA M LB where
  converse-incidence-ℤ₍ₚ₎ = Inc.converse-incidence {m₁} {m₂} {k} {d} srcA dstA srcB dstB b w (λ e → classify b (w e)) LA M LB

{-# OPTIONS --safe --without-K #-}
-- `Tensor.LocalSubrankConverseTw.converse` over ℤ₍ₚ₎, with the order dichotomy supplied by
-- `Arithmetic.LocalValuation.classify`: for every b and w, each w_e is either of p-adic order ≤ b or
-- divisible by p^(b+1), so `converse-ℤ₍ₚ₎` needs no hypothesis on w.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Tensor.LocalSubrankConverseLocal (q : ℕ) (pp : Prime (suc (suc q))) where

open import Arithmetic.LocalValuation q pp
open import Arithmetic.LocalInteger using (ℤ₍ₚ₎)
open import Tensor.PowerWeightedDiagonal (ℤ₍ₚ₎ _ pp) uniformizer using (pow)
open import Tensor.LocalSubrankConverseTw (ℤ₍ₚ₎ _ pp) uniformizer uniformizer≉0 uniformizer-nonunit uniformizer-domain zero?
  as Tw

module _ {r s k d} b A B w LA M LB where
  converse-ℤ₍ₚ₎ = Tw.converse {r} {s} {k} {d} b A B w (λ e → classify b (w e)) LA M LB

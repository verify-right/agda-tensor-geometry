{-# OPTIONS --safe --without-K #-}
-- W₂(ℤ) for an arbitrary prime p as a commutative ring, from the `Carry` of
-- `Arithmetic.WittLength2CarryInteger` via `Arithmetic.WittLength2CarryBundle`.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittLength2CarryIntegerBundle (n : ℕ) (prime : Prime (suc n)) where

open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ZP
open import Arithmetic.WittLength2CarryInteger n prime using (ℤ-Carry)
import Arithmetic.WittLength2CarryBundle ZP.+-*-commutativeRing as B

W₂ℤ-CommutativeRing : CommutativeRing _ _
W₂ℤ-CommutativeRing = B.W₂-CommutativeRing ℤ-Carry

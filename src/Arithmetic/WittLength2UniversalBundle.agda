{-# OPTIONS --safe --without-K #-}
-- W₂(R), the p-typical Witt vectors of length two, as a commutative ring for every prime p and every commutative ring R,
-- from `Arithmetic.WittLength2CarryUniversal.universal-Carry` and `Arithmetic.WittLength2CarryBundle`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittLength2UniversalBundle (n : ℕ) (prime : Prime (suc n)) {c ℓ} (R : CommutativeRing c ℓ) where

open import Arithmetic.WittLength2CarryUniversal n prime R using (universal-Carry)
import Arithmetic.WittLength2CarryBundle R as B

W₂-CommutativeRing : CommutativeRing c ℓ
W₂-CommutativeRing = B.W₂-CommutativeRing universal-Carry

{-# OPTIONS --safe --without-K #-}
-- Flattening ranks of small rational tensors, computed by `rk-computes`.
module Arithmetic.TensorFlatteningExample where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Tensor.Finite (CommutativeRing.commutativeSemiring +-*-commutativeRing) using (Tensor)
open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRankCompute using (rank-value)

-- The 2 × 2 identity as a tensor on two legs, and the all-ones tensor.
EPR ones : Tensor (2 ∷ 2 ∷ [])
EPR (zero , zero , tt) = 1ℚ
EPR (suc zero , suc zero , tt) = 1ℚ
EPR _ = 0ℚ
ones _ = 1ℚ

-- Leg 0 against leg 1.
cut : Sel (2 ∷ 2 ∷ [])
cut = true , false , tt

EPR-rank : rk cut EPR ≡ 2
EPR-rank = trans (rk-computes cut EPR) refl

ones-rank : rk cut ones ≡ 1
ones-rank = trans (rk-computes cut ones) refl

-- The flattening rank of the 2 × 2 identity is at most its number of rows, and a nonzero tensor has rank ≥ 1.
open import Data.Nat.Base using (_≤_; s≤s; z≤n)
open import Arithmetic.TensorFlatteningPure using (rk-entry)

EPR-positive : 1 ≤ rk cut EPR
EPR-positive = rk-entry cut EPR (zero , zero , tt) (λ ())

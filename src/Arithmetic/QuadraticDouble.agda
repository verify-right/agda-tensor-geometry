{-# OPTIONS --safe --without-K #-}
-- The quadratic extension R[√d] of a commutative ring R: another name for
-- `Ring.QuadraticExtension` (agda-linear-algebra). Iterating it over ℚ gives
-- the radical tower of `Arithmetic.RadicalTower`.
open import Algebra.Bundles using (CommutativeRing)

module Arithmetic.QuadraticDouble
  {c ℓ} (R : CommutativeRing c ℓ) (d : CommutativeRing.Carrier R) where

open import Ring.QuadraticExtension R d public

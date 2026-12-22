{-# OPTIONS --safe --without-K #-}
-- One node, n = 0, over ℚ. The weight is constantly 1 and the centre index
-- is zero. At k = 0 the copy count suc (0 · 6 · 0²)⁴ is 1, and `composed 0`
-- is the restriction. At the single index, its matrices send that one copy of
-- the degree-zero source power to 1ℚ.
module Arithmetic.SquareSupplyPowerExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero)
open import Data.List.Base using (length; _∷_; [])
open import Data.Nat.Base using (_*_; _^_; suc; s≤s; z≤n)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open CommutativeRing +-*-commutativeRing using (commutativeSemiring)
open import Arithmetic.SquarePowerRestriction +-*-commutativeRing using (cutoff)
open import Arithmetic.SquareTargetLeadExample using (as; sep; w)
open import Tensor.Index using (Index)
open import Tensor.Finite commutativeSemiring using (act)
open import Tensor.Restriction commutativeSemiring using (module Restricts)
open import Tensor.Legwise using (module Ops)
open Ops commutativeSemiring using (power)
open import Arithmetic.CopyRestriction commutativeSemiring using (⟨_⟩⊗_)
import Arithmetic.SquareActionCollapse +-*-commutativeRing as Collapse
import Arithmetic.SquareSupplyRestriction commutativeSemiring as Source
import Arithmetic.SquareSupplyPower +-*-commutativeRing as SupplyPower

open SupplyPower.At as sep 0 zero refl (s≤s z≤n) w using (composed)

count : suc (0 * cutoff 0) ^ 4 ≡ 1
count = refl

one-copy = composed 0

private
  module X = Collapse.At as sep 0 zero refl (s≤s z≤n) w
  open Source.At X.q (length as) using (source)
  open X using (C)
  open Restricts one-copy using (maps)
  ix : Index (1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ [])
  ix = zero , zero , zero , zero , zero , tt

-- The single index of the one-copy degree-zero power. The target entry is 1ℚ.
entry : act maps (⟨ 1 ⟩⊗ power (source C) 0) ix ≡ 1ℚ
entry = refl

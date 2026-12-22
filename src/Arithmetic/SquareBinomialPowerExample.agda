{-# OPTIONS --safe --without-K #-}
-- At n = k = 1 the binomial copy count choose (cutoff 1 + 4, 4) equals
-- slots 4 (cutoff 1) = 210 (SlotCountExample.slots-4-6), strictly below the
-- padded count suc (1 * cutoff 1) ^ 4 = 2401 (SquarePowerRestrictionExample.copies).
-- Importing Arithmetic.SquareBinomialPower here is what checks the restriction type.
module Arithmetic.SquareBinomialPowerExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (suc; _*_; _^_; _+_; _<_)
open import Data.Nat.Properties using (_<?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Probability.FixedWeight using (choose)
import Polynomial.ListRing

open import Arithmetic.SquarePowerRestriction +-*-commutativeRing using (cutoff)
import Arithmetic.SquareBinomialPower +-*-commutativeRing as SBP

private
  R = CommutativeRing.commutativeSemiring +-*-commutativeRing
  P = CommutativeRing.commutativeSemiring (Polynomial.ListRing.polyRing +-*-commutativeRing)

open import Arithmetic.ListMapDegeneration +-*-commutativeRing using (laws)
open import Tensor.Extraction R P laws using (slots)
open import Arithmetic.SlotCount R P laws using (slots≡choose)
open import Arithmetic.SlotCountExample using (slots-4-6)
open import Arithmetic.SquarePowerRestrictionExample using (copies)

slots-is-binomial : slots 4 (cutoff 1) ≡ choose (cutoff 1 + 4) 4
slots-is-binomial = slots≡choose 4 (cutoff 1)

binomial-value : choose ((1 * cutoff 1) + 4) 4 ≡ 210
binomial-value = trans (sym slots-is-binomial) slots-4-6

padded-value : suc (1 * cutoff 1) ^ 4 ≡ 2401
padded-value = copies

binomial-below-padded : 210 < 2401
binomial-below-padded = from-yes (210 <? 2401)

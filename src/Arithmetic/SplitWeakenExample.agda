{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.SplitWeaken: weakening a split from denominator 16 to 4.
module Arithmetic.SplitWeakenExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero)
open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Integer.Base using (ℤ; +_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix)
open import Integer.TwoError using (Split; split; Dyadic)
open import Arithmetic.SplitWeaken using (weaken; dyadic-weaken)

open Split

-- A 1×1 matrix Y = 16, approximated exactly by A = C = 16, so C - A = 0 is a multiple of
-- any denominator; in particular it is a multiple of 16.
Y : Matrix 1 1
Y _ _ = + 16

16∣0 : + 16 ∣ (+ 16 - + 16)
16∣0 = divides (+ 0) refl

P16 : Split (+ 16) Y
P16 = split (λ _ _ → + 16) (λ _ _ → + 16) (λ _ _ → 16∣0)

-- 4 ∣ 16, so P16 weakens directly to a split at denominator 4.
4∣16 : + 4 ∣ + 16
4∣16 = divides (+ 4) refl

P4 : Split (+ 4) Y
P4 = weaken 4∣16 P16

-- The weakened split still has A = C = 16, exactly as P16 does.
_ : A P4 zero zero ≡ + 16
_ = refl

-- 16 = 2^(0 + suc 3) and 4 = 2^(0 + suc 1); the same weakening follows from 1 ≤ 3 at
-- precision b = 0, without exhibiting the divisor 2^2 = 4 by hand.
P16′ : Dyadic 0 3 Y
P16′ = P16

P4′ : Dyadic 0 1 Y
P4′ = dyadic-weaken {b = 0} {q = 1} {q' = 3} (s≤s z≤n) P16′

-- dyadic-weaken keeps the same approximation as well.
_ : A P4′ zero zero ≡ + 16
_ = refl

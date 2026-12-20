{-# OPTIONS --safe --without-K #-}
-- A computed check for Arithmetic.SplitToleranceScale, and the reflection
-- failure at t = 0.
--
-- 1. A 1×1 perfect-cancellation split P : Split (+ 1) Y with A = C = 0 and
--    Y 0 0 = + 5. Its low error L P is the constant matrix + 5, so
--    Within 0 0 P reads + 25 ≤ + 0, which fails: ¬ Within 0 0 P.
-- 2. rescale (+ 3) P transports Within 0 0 both ways by
--    Arithmetic.SplitToleranceScale.Within-rescale, since + 3 ≠ + 0.
-- 3. rescale (+ 0) P collapses A, C, L and Y′ = 0 · Y to the zero matrix,
--    so Within 0 0 (rescale (+ 0) P) holds unconditionally — + 0 ≤ + 0 —
--    even though Within 0 0 P fails. Reflection, the implication
--    Within u v (rescale t P) → Within u v P, is therefore false at t = 0:
--    this is exactly why Within-rescale needs t ≠ 0.
module Arithmetic.SplitToleranceScaleExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero)
open import Data.Nat.Base using (z≤n)
open import Data.Integer.Base using (ℤ; +_; _-_; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (divides)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation using (¬_)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix)
open import Matrix.Frobenius R using (energy)
open import Integer.TwoError using (Split; split; module Split)
open Split
open import Arithmetic.SplitRescale using (rescale)
open import Arithmetic.SplitToleranceScale using (Within-rescale)

-- The 1×1 matrix Y = (+5).
Y : Matrix 1 1
Y zero zero = + 5

-- A perfect split of Y at denominator + 1, with A = C = 0, so L P = Y.
P : Split (+ 1) Y
P = split (λ _ _ → + 0) (λ _ _ → + 0) (λ i j → divides (+ 0) refl)

-- L P is the constant matrix + 5.
_ : L P zero zero ≡ + 5
_ = refl

-- Within 0 0 P reads + 25 ≤ + 0 and fails.
¬within-P : ¬ Within P 0 0
¬within-P (+≤+ ())

------------------------------------------------------------------------
-- Rescaling by a nonzero t transports Within both ways

-- rescale (+ 3) P still fails Within 0 0: if it held, Within-rescale's
-- `from` arm (valid since + 3 ≠ + 0) would transport it back to the
-- (false) original witness ¬within-P.
¬within-rescale-3-P : ¬ Within (rescale (+ 3) P) 0 0
¬within-rescale-3-P h = ¬within-P (Equivalence.from (Within-rescale {u = 0} {v = 0} (+ 3) (λ ()) P) h)

------------------------------------------------------------------------
-- Reflection fails at t = 0

-- rescale (+ 0) P collapses every entry to 0, so Within 0 0 holds there
-- unconditionally: + 1 * + 0 ≤ + 0 * + 0, i.e. + 0 ≤ + 0.
within-rescale-0-P : Within (rescale (+ 0) P) 0 0
within-rescale-0-P = +≤+ z≤n

-- Reflection — recovering Within 0 0 P from Within 0 0 (rescale t P) — is
-- false at t = 0: it would contradict ¬within-P.
reflection-fails-at-0 : ¬ (Within (rescale (+ 0) P) 0 0 → Within P 0 0)
reflection-fails-at-0 f = ¬within-P (f within-rescale-0-P)

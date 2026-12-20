{-# OPTIONS --safe --without-K #-}
-- A computed check for Arithmetic.SplitExactPower, on a 1×1 integer matrix.
--
-- Y = [3] is split perfectly against itself (A = C = 3) at denominator 5,
-- so its low error is 0. `amplify P 2` splits `power 2 Y = [9]` (since
-- power 0 Y = [1], power 1 Y = Y ⊗ [1] = [3], power 2 Y = Y ⊗ [3] = [9]),
-- and `amplify-within` gives `Within (amplify P 2) 0 0` without unfolding
-- the power by hand. Deciding the same inequality directly on the concrete
-- 1×1 matrices produces the same witness.
module Arithmetic.SplitExactPowerExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero)
open import Data.Integer.Base using (ℤ; +_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (divides)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Relation.Nullary.Decidable using (from-yes)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix; power; _≋_)
open import Integer.TwoError using (Split; split; amplify; module Split)
open import Arithmetic.SplitExactPower using (amplify-within; amplify-L-zero)
open Split

-- Y = [3], split perfectly against itself at denominator 5: C − A = 0 is a
-- multiple of 5.
Y : Matrix 1 1
Y _ _ = + 3

private
  self-sub : ∀ x → x - x ≡ + 0
  self-sub = solve-∀

P : Split (+ 5) Y
P = split Y Y (λ _ _ → divides (+ 0) (trans (self-sub (Y zero zero)) (sym (Z.*-zeroˡ (+ 5)))))

-- C P agrees with Y entrywise, by construction.
perfect : C P ≋ Y
perfect _ _ = refl

-- power 0 Y = [1], power 1 Y = [3], power 2 Y = [9].
_ : power 2 Y zero zero ≡ + 9
_ = refl

-- The low error of amplify P 2 vanishes at the single entry.
_ : L (amplify P 2) zero zero ≡ + 0
_ = amplify-L-zero P perfect 2 zero zero

-- Within 0 0 holds for amplify P 2, by Arithmetic.SplitExactPower.
within-amplify-2 : Within (amplify P 2) 0 0
within-amplify-2 = amplify-within P perfect 2

-- The same fact, decided directly on the concrete 1×1 split: + 1 * 0 ≤ + 0 * 81.
_ : Within (amplify P 2) 0 0
_ = from-yes (check (amplify P 2) 0 0)

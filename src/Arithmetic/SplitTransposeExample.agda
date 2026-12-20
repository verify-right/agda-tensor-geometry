{-# OPTIONS --safe --without-K #-}
-- A computed check for Arithmetic.SplitTranspose, on a rectangular 2×3
-- integer matrix.
--
-- 1. energy-transpose: the 2×3 matrix Y with rows (1,2,3) and (4,5,6) has
--    energy 1+4+9+16+25+36 = 91, and so does its 3×2 transpose — both sides
--    compute to the same numeral.
-- 2. Y is split perfectly against itself (A = C = Y) at an arbitrary
--    divisor, so the low error L vanishes and Within 0 0 holds. The
--    transposed split (`Arithmetic.SplitTranspose.transpose`) satisfies
--    Within 0 0 as well, two ways: directly, by deciding the transposed
--    inequality, and by transporting the original witness across
--    Within-transpose. Both produce the same proposition.
module Arithmetic.SplitTransposeExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Divisibility.Signed using (divides)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Relation.Nullary.Decidable using (from-yes)

private
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix; _ᵀ)
open import Matrix.Frobenius R using (energy)
open import Integer.TwoError using (Split; split; module Split)
open Split
open import Arithmetic.SplitTranspose using (energy-transpose; transpose; Within-transpose)

-- Rows (1,2,3) and (4,5,6).
Y : Matrix 2 3
Y zero zero = + 1
Y zero (suc zero) = + 2
Y zero (suc (suc zero)) = + 3
Y (suc zero) zero = + 4
Y (suc zero) (suc zero) = + 5
Y (suc zero) (suc (suc zero)) = + 6

-- energy Y = 1² + 2² + 3² + 4² + 5² + 6² = 91.
_ : energy Y ≡ + 91
_ = refl

-- Transposition does not change that sum.
_ : energy (Y ᵀ) ≡ + 91
_ = energy-transpose Y

------------------------------------------------------------------------
-- A perfect split of Y, at an arbitrary divisor, and its transpose

-- x − x ≡ 0, the ring identity behind the divisibility side condition of a
-- perfect split (A = C = Y).
private
  self-sub : ∀ x → x - x ≡ + 0
  self-sub = solve-∀

P : Split (+ 4) Y
P = split Y Y (λ i j → divides (+ 0) (trans (self-sub (Y i j)) (sym (Z.*-zeroˡ (+ 4)))))

-- The low error L P vanishes entrywise, so Within 0 0 P holds: deciding it
-- computes + 1 * energy (L P) ≤ + 0 * energy Y, i.e. 0 ≤ 0.
within-P : Within P 0 0
within-P = from-yes (check P 0 0)

-- The transposed split satisfies Within 0 0 as well, decided directly on
-- Split (+ 4) (Y ᵀ).
within-transpose-P : Within (transpose P) 0 0
within-transpose-P = from-yes (check (transpose P) 0 0)

-- The same fact, obtained instead by transporting within-P across
-- Within-transpose — agreeing with the direct computation above.
_ : Within (transpose P) 0 0
_ = Equivalence.to (Within-transpose {u = 0} {v = 0} P) within-P

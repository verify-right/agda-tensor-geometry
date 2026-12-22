{-# OPTIONS --safe --without-K #-}
-- Worked instances of `Arithmetic.SmithRationalBlock.Scaling`.
--
-- First the 2 × 3 matrix of rank r = 1 whose only diagonal entry is 2, with
-- the supplied inverse 1/2. Row 0 is scaled by 1/2 and row 1 is left alone,
-- so P · D · Q is the 2 × 3 matrix carrying a single 1 in the corner. Every
-- entry below is a closed rational, so each equation holds by `refl`.
--
-- Then r = 0 on a 1 × 1 matrix: D and block are the zero matrix and P and Q
-- are identities, with no diagonal entry and no inverse to supply.
module Arithmetic.SmithRationalBlockExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_; _*_; 1/_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  S : CommutativeSemiring _ _
  S = CommutativeRing.commutativeSemiring +-*-commutativeRing

open CommutativeSemiring S using (semiring)
open import Matrix.Base semiring using (Matrix; _·_)
open import Arithmetic.TwoSiteSplitFactors S using (block)
open import Arithmetic.SmithRationalBlock using (module Scaling)

two : ℚ
two = + 2 / 1

half : ℚ
half = 1/ two

-- The supplied two-sided inverse of the single diagonal entry.
half*two : half * two ≡ 1ℚ
half*two = refl

two*half : two * half ≡ 1ℚ
two*half = refl

------------------------------------------------------------------------
-- r = 1 inside a 2 × 3 matrix.

module Rank1 where
  open Scaling {2} {3} {1} (s≤s z≤n) (s≤s z≤n)
       (λ _ → two) (λ _ → half) (λ _ → half*two) (λ _ → two*half)
       public

  -- The diagonal entry and the rest of row 0.
  D-00 : D zero zero ≡ two
  D-00 = refl

  D-01 : D zero (suc zero) ≡ 0ℚ
  D-01 = refl

  D-02 : D zero (suc (suc zero)) ≡ 0ℚ
  D-02 = refl

  -- Row 1 lies outside the leading block, so it is 0ℚ at every column.
  D-row1 : ∀ j → D (suc zero) j ≡ 0ℚ
  D-row1 zero = refl
  D-row1 (suc zero) = refl
  D-row1 (suc (suc zero)) = refl

  -- The scaling matrix: 1/2 on row 0, 1 on row 1.
  P-00 : P zero zero ≡ half
  P-00 = refl

  P-11 : P (suc zero) (suc zero) ≡ 1ℚ
  P-11 = refl

  -- One inverse law, entry by entry in the 2 × 2 corner.
  Pinv·P-00 : (Pinv · P) zero zero ≡ 1ℚ
  Pinv·P-00 = refl

  Pinv·P-01 : (Pinv · P) zero (suc zero) ≡ 0ℚ
  Pinv·P-01 = refl

  -- The corner equation at the only nonzero position of the block.
  corner-00 : (P · D · Q) zero zero ≡ 1ℚ
  corner-00 = refl

  block-00 : block {2} {3} {1} (s≤s z≤n) (s≤s z≤n) zero zero ≡ 1ℚ
  block-00 = refl

  corner-10 : (P · D · Q) (suc zero) zero ≡ 0ℚ
  corner-10 = refl

------------------------------------------------------------------------
-- r = 0 inside a 1 × 1 matrix: the zero matrix and the identities.

module Rank0 where
  open Scaling {1} {1} {0} z≤n z≤n (λ ()) (λ ()) (λ ()) (λ ()) public

  D-zero : D zero zero ≡ 0ℚ
  D-zero = refl

  block-zero : block {1} {1} {0} z≤n z≤n zero zero ≡ 0ℚ
  block-zero = refl

  P-identity : P zero zero ≡ 1ℚ
  P-identity = refl

  corner-zero : (P · D · Q) zero zero ≡ 0ℚ
  corner-zero = refl

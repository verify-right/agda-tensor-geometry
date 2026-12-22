{-# OPTIONS --safe --without-K #-}
-- Two instances of `Arithmetic.TwoSiteSplitFactors.Factors` over ℕ.
--
-- Rank 1: P, Pinv, Q, Qinv are the 2×2 and 3×3 identity matrices (0-1
-- matrices whose products are the identity by refl), and X is already the
-- 2×3 rank-1 corner block, so P · X · Q ≋ block holds by refl.
--
-- Rank 0: m = n = 1, r = 0; X is the zero matrix, and the corner block at
-- rank 0 is the zero matrix as well, so P · X · Q ≋ block again holds by
-- refl, with every sum over Fin 0 vanishing.
module Arithmetic.TwoSiteSplitFactorsExample where

open import Data.Nat.Base using (zero; suc; z≤n; s≤s)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Algebra.Bundles using (module CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (semiring)
open import Data.Fin.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (refl)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; O)
import Arithmetic.TwoSiteSplitFactors +-*-commutativeSemiring as S
import Arithmetic.TwoSiteNormalForm +-*-commutativeSemiring as T

------------------------------------------------------------------------
-- Rank 1: m = 2, n = 3, r = 1.

module Rank1 where

  P : Matrix 2 2
  P zero zero = 1
  P zero (suc zero) = 0
  P (suc zero) zero = 0
  P (suc zero) (suc zero) = 1

  Pinv : Matrix 2 2
  Pinv = P

  Q : Matrix 3 3
  Q zero zero = 1
  Q zero (suc zero) = 0
  Q zero (suc (suc zero)) = 0
  Q (suc zero) zero = 0
  Q (suc zero) (suc zero) = 1
  Q (suc zero) (suc (suc zero)) = 0
  Q (suc (suc zero)) zero = 0
  Q (suc (suc zero)) (suc zero) = 0
  Q (suc (suc zero)) (suc (suc zero)) = 1

  Qinv : Matrix 3 3
  Qinv = Q

  P-left : Pinv · P ≋ I
  P-left zero zero = refl
  P-left zero (suc zero) = refl
  P-left (suc zero) zero = refl
  P-left (suc zero) (suc zero) = refl

  P-right : P · Pinv ≋ I
  P-right zero zero = refl
  P-right zero (suc zero) = refl
  P-right (suc zero) zero = refl
  P-right (suc zero) (suc zero) = refl

  Q-left : Qinv · Q ≋ I
  Q-left zero zero = refl
  Q-left zero (suc zero) = refl
  Q-left zero (suc (suc zero)) = refl
  Q-left (suc zero) zero = refl
  Q-left (suc zero) (suc zero) = refl
  Q-left (suc zero) (suc (suc zero)) = refl
  Q-left (suc (suc zero)) zero = refl
  Q-left (suc (suc zero)) (suc zero) = refl
  Q-left (suc (suc zero)) (suc (suc zero)) = refl

  Q-right : Q · Qinv ≋ I
  Q-right zero zero = refl
  Q-right zero (suc zero) = refl
  Q-right zero (suc (suc zero)) = refl
  Q-right (suc zero) zero = refl
  Q-right (suc zero) (suc zero) = refl
  Q-right (suc zero) (suc (suc zero)) = refl
  Q-right (suc (suc zero)) zero = refl
  Q-right (suc (suc zero)) (suc zero) = refl
  Q-right (suc (suc zero)) (suc (suc zero)) = refl

  -- The rank-1 corner matrix itself.
  X : Matrix 2 3
  X zero zero = 1
  X zero (suc zero) = 0
  X zero (suc (suc zero)) = 0
  X (suc zero) zero = 0
  X (suc zero) (suc zero) = 0
  X (suc zero) (suc (suc zero)) = 0

  corner : P · X · Q ≋ S.block (s≤s z≤n) (s≤s z≤n)
  corner zero zero = refl
  corner zero (suc zero) = refl
  corner zero (suc (suc zero)) = refl
  corner (suc zero) zero = refl
  corner (suc zero) (suc zero) = refl
  corner (suc zero) (suc (suc zero)) = refl

  open S.Factors (s≤s z≤n) (s≤s z≤n) P Pinv Q Qinv P-left P-right Q-left Q-right X corner

  -- Fed into TwoSiteNormalForm.Factors, as intended.
  open T.Factors U V L Rgt leftInv rightInv renaming (X to X′)

  check : X ≋ X′
  check = factors

------------------------------------------------------------------------
-- Rank 0: m = n = 1, r = 0, X the zero matrix.

module Rank0 where

  P : Matrix 1 1
  P zero zero = 1

  Pinv : Matrix 1 1
  Pinv = P

  Q : Matrix 1 1
  Q zero zero = 1

  Qinv : Matrix 1 1
  Qinv = Q

  P-left : Pinv · P ≋ I
  P-left zero zero = refl

  P-right : P · Pinv ≋ I
  P-right zero zero = refl

  Q-left : Qinv · Q ≋ I
  Q-left zero zero = refl

  Q-right : Q · Qinv ≋ I
  Q-right zero zero = refl

  X : Matrix 1 1
  X zero zero = 0

  corner : P · X · Q ≋ S.block {r = 0} z≤n z≤n
  corner zero zero = refl

  open S.Factors {r = 0} z≤n z≤n P Pinv Q Qinv P-left P-right Q-left Q-right X corner

  zero-case : X ≋ O
  zero-case zero zero = refl

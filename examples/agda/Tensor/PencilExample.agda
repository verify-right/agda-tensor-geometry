{-# OPTIONS --safe --without-K #-}
-- Pencils over ℤ checked by computation.
--   S = [[1,1],[0,1]], S⁻¹ = [[1,−1],[0,1]], eigenvalues (2,3): S diag(2,3) S⁻¹ = [[2,1],[0,3]].
module Tensor.PencilExample where

open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeSemiring)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (Matrix; I)
open import Tensor.Finite +-*-commutativeSemiring using (sum)
import Tensor.Decomposition +-*-commutativeSemiring as E
open import Tensor.PencilExact +-*-commutativeSemiring using (diagonalizable-exact; pencil)
open import Tensor.PencilSingular +-*-commutativeSemiring using (singular-column; E₀₀)

S Sinv B : Matrix 2 2
S zero zero = + 1
S zero (suc zero) = + 1
S (suc zero) zero = + 0
S (suc zero) (suc zero) = + 1
Sinv zero zero = + 1
Sinv zero (suc zero) = -[1+ 0 ]
Sinv (suc zero) zero = + 0
Sinv (suc zero) (suc zero) = + 1
B zero zero = + 2
B zero (suc zero) = + 1
B (suc zero) zero = + 0
B (suc zero) (suc zero) = + 3

λs : Fin 2 → ℤ
λs zero = + 2
λs (suc zero) = + 3

-- (I, B) has exact rank at most 2; every equation holds by computation.
diag-example : E.Exact (pencil I B) 2
diag-example = diagonalizable-exact S Sinv λs B
  (λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl })
  (λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl })

-- Singular pencil (E₀₀, [[5,0],[7,0]]).
C : Matrix 2 2
C zero zero = + 5
C zero (suc zero) = + 0
C (suc zero) zero = + 7
C (suc zero) (suc zero) = + 0

singular-example : E.Exact (pencil E₀₀ C) 2
singular-example = singular-column C refl refl

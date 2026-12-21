{-# OPTIONS --safe --without-K #-}
-- A 2×3 rank-1 matrix, factored through a 1-dimensional middle, restricts
-- both ways to the 1×1 identity. Equality of ℕ is propositional, so the
-- two inverse laws compute.
module Arithmetic.TwoSiteNormalFormExample where

open import Data.Nat.Base using (zero; suc)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Algebra.Bundles using (module CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (semiring)
open import Data.Fin.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I)
open import Tensor.Restriction +-*-commutativeSemiring using (Restricts)
import Arithmetic.TwoSiteNormalForm +-*-commutativeSemiring as T

U : Matrix 2 1
U zero          zero = 1
U (suc zero)    zero = 0

L : Matrix 1 2
L zero zero       = 1
L zero (suc zero) = 0

V : Matrix 1 3
V zero zero             = 1
V zero (suc zero)       = 0
V zero (suc (suc zero)) = 0

R : Matrix 3 1
R zero                zero = 1
R (suc zero)          zero = 0
R (suc (suc zero))    zero = 0

leftInv : L · U ≋ I
leftInv zero zero = refl

rightInv : V · R ≋ I
rightInv zero zero = refl

open T.Factors U V L R leftInv rightInv

corner : X zero zero ≡ 1
corner = refl

to-id : Restricts (T.asTensor X) T.idTensor
to-id = to-identity

from-id : Restricts T.idTensor (T.asTensor X)
from-id = from-identity

{-# OPTIONS --safe --without-K #-}
-- Two computations for Arithmetic.VanishingLeg over ℕ.
--
-- zero-matrix-example: a three-leg spine of shape (2∷2∷2∷[]) to
--   (2∷2∷2∷[]) whose middle matrix is constantly 0 (the rest arbitrary),
--   evaluated at the index (0,0,0), equals 0.
-- dim0-example: a three-leg spine from input shape (2∷0∷2∷[]) to output
--   shape (2∷3∷2∷[]); the middle leg has input dimension 0 and an
--   arbitrary matrix, so its input tensor is vacuous. Evaluated at the
--   output index (0,1,0), the action equals 0.
module Arithmetic.VanishingLegExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  R : CommutativeSemiring _ _
  R = +-*-commutativeSemiring

open import Matrix.Base (CommutativeSemiring.semiring R) using (Matrix; O)
open import Tensor.Finite R using (Tensor)
import Tensor.Finite R as F
open import Arithmetic.VanishingLeg R using (zero-later; dim0-later)

------------------------------------------------------------------------
-- A zero matrix at the middle leg.

A C : Matrix 2 2
A zero    zero    = 3
A zero    (suc _) = 1
A (suc _) zero    = 2
A (suc _) (suc _) = 4
C = A

T₁ : Tensor (2 ∷ 2 ∷ 2 ∷ [])
T₁ _ = 7

As₁ : F.Maps (2 ∷ 2 ∷ 2 ∷ []) (2 ∷ 2 ∷ 2 ∷ [])
As₁ = A F.∷ (O F.∷ (C F.∷ F.[]))

zero-matrix-example : F.act As₁ T₁ (zero , zero , zero , tt) ≡ 0
zero-matrix-example = refl

zero-matrix-example′ : F.act As₁ T₁ (zero , zero , zero , tt) ≡ 0
zero-matrix-example′ = zero-later {f = 2} A (C F.∷ F.[]) T₁ (zero , zero , zero , tt)

------------------------------------------------------------------------
-- A middle leg of input dimension 0; its input tensor is vacuous.

B : Matrix 3 0
B _ ()

T₂ : Tensor (2 ∷ 0 ∷ 2 ∷ [])
T₂ (_ , () , _)

As₂ : F.Maps (2 ∷ 3 ∷ 2 ∷ []) (2 ∷ 0 ∷ 2 ∷ [])
As₂ = A F.∷ (B F.∷ (C F.∷ F.[]))

dim0-example : F.act As₂ T₂ (zero , suc zero , zero , tt) ≡ 0
dim0-example = refl

dim0-example′ : F.act As₂ T₂ (zero , suc zero , zero , tt) ≡ 0
dim0-example′ = dim0-later A B (C F.∷ F.[]) T₂ (zero , suc zero , zero , tt)

{-# OPTIONS --safe --without-K #-}
-- Converse of `Tensor.LocalSubrank.local-subrank-easy` for unoriented incidence matrices of two forests.
--
-- A and B are the unoriented incidence matrices of graphs on a common edge set, each of which peels to the empty graph by
-- leaf elimination (`Matrix.IncidenceForest`), mapped into R by a ring homomorphism f : ℤ → R.  By
-- `Matrix.IncidenceForestUnitMinored` all their minors are 0 or units, so `converse-unit` applies with no further hypothesis
-- on A and B.  The peeling hypothesis cannot be dropped: the unoriented triangle has determinant 2
-- (`Matrix.IncidenceUnoriented.triangle-det`), not a unit in ℤ₍₂₎.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (Dec)
module Tensor.LocalSubrankConverseForest {c ℓ} (R : CommutativeRing c ℓ) (π : CommutativeRing.Carrier R)
  (π≉0 : CommutativeRing._≈_ R π (CommutativeRing.0# R) → ⊥)
  (nonunit : ∀ x → CommutativeRing._≈_ R (CommutativeRing._*_ R π x) (CommutativeRing.1# R) → ⊥)
  (domain : ∀ x y → CommutativeRing._≈_ R (CommutativeRing._*_ R x y) (CommutativeRing.0# R)
          → CommutativeRing._≈_ R x (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R y (CommutativeRing.0# R))
  (zero? : ∀ x → Dec (CommutativeRing._≈_ R x (CommutativeRing.0# R)))
  (f : ℤ → CommutativeRing.Carrier R)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing +-*-commutativeRing) (CommutativeRing.rawRing R) f) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Matrix.IncidenceUnoriented using (unoriented)
import Matrix.IncidenceForest as F
import Matrix.IncidenceForestMinors as FM
import Matrix.IncidenceForestUnitMinored as FU
open import Tensor.LocalSubrankConverseUnit R π π≉0 nonunit domain zero? as CU

module _ {m₁ m₂ k d : ℕ} (srcA dstA : Fin k → Fin m₁) (srcB dstB : Fin k → Fin m₂) where

  incA : Fin m₁ → Fin k → CommutativeRing.Carrier R
  incA i j = f (unoriented srcA dstA i j)

  incB : Fin m₂ → Fin k → CommutativeRing.Carrier R
  incB i j = f (unoriented srcB dstB i j)

  module _ {bA bB} (pA : F.PeelTo srcA dstA (FM.All srcA dstA) bA) (zA : F.Empty srcA dstA bA)
                   (pB : F.PeelTo srcB dstB (FM.All srcB dstB) bB) (zB : F.Empty srcB dstB bB)
           b w cls LA M LB where
    converse-forest = CU.converse-unit {m₁} {m₂} {k} {d} b incA incB w
      (FU.forest-unit-minored R f hom srcA dstA pA zA) (FU.forest-unit-minored R f hom srcB dstB pB zB) cls LA M LB

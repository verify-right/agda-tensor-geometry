{-# OPTIONS --safe --without-K #-}
-- B = (1, 1)ᵀ over ℤ has the nonzero 1 × 1 minor B[0,0] = 1, so det(BᵀB) = 2 is cancellable;
-- the zero column has no nonzero minor and det(BᵀB) = 0 (`gram-det-zero`).
module Matrix.GramPositiveExample where

open import Data.Integer.Base using (ℤ; 0ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.GramProjector ZP.+-*-commutativeRing using (gram-det; Cancel)
open import Matrix.GramPositive ZP.+-*-commutativeRing using (rowsOf)
open import Matrix.GramPositiveInstances

B : Matrix 2 1
B _ _ = + 1

minor≢0 : ¬ det (rowsOf B (zero ∷ [])) ≡ 0ℤ
minor≢0 ()

cancel : Cancel (gram-det B)
cancel = ℤ-gram.gram-det-cancel B (zero ∷ []) minor≢0

gram-det-B : gram-det B ≡ + 2
gram-det-B = refl

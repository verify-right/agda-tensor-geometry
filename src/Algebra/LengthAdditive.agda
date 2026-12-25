{-# OPTIONS --safe --without-K #-}
-- Valuation of the determinant of a block-upper-triangular presentation.
-- For square P (k × k) and S (n × n) with nonzero determinants and any C,
--   v_π(det [P C; 0 S]) = v_π(det B) + v_π(det S),
-- from `Matrix.BlockTriangularDeterminant.det-ut` and v(xy) = v(x) + v(y).
-- With `Algebra.SmithDeterminantLength.det-valuation` this says: the π-adic pivot sum
-- (the length of the cokernel) of a block-triangular presentation is the sum over the diagonal blocks.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.LengthAdditive {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.Determinant R using (det)
open import Matrix.BlockTriangularDeterminant R using (ut; det-ut)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; valuation-mul; *-nz)
open import Algebra.SmithLocalExponents R using (exponent-cong)

-- det [P C; 0 S] is nonzero when det B and det S are.
det-ut-nz : (U : Uniformizer) {k n : ℕ} (B : Matrix k k) (C : Matrix k n) (S : Matrix n n) →
  ¬ (det B ≈ 0#) → ¬ (det S ≈ 0#) → ¬ (det (ut B C S) ≈ 0#)
det-ut-nz U B C S p≢0 s≢0 z = *-nz U p≢0 s≢0 (trans (sym (det-ut B C S)) z)

valuation-ut : (U : Uniformizer) {k n : ℕ} (B : Matrix k k) (C : Matrix k n) (S : Matrix n n)
  (p≢0 : ¬ (det B ≈ 0#)) (s≢0 : ¬ (det S ≈ 0#)) →
  valuation U (det (ut B C S)) (det-ut-nz U B C S p≢0 s≢0)
    P.≡ valuation U (det B) p≢0 ℕ.+ valuation U (det S) s≢0
valuation-ut U B C S p≢0 s≢0 =
  P.trans (exponent-cong U (det-ut-nz U B C S p≢0 s≢0) (*-nz U p≢0 s≢0) (det-ut B C S))
          (valuation-mul U _ _ p≢0 s≢0)

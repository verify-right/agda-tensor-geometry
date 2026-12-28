{-# OPTIONS --safe --without-K #-}
-- Determinant and Smith pivots: for a square matrix A with Smith form D = U·A·V (U, V invertible),
-- det A and the product d₀⋯d_{n−1} of the pivots are associates, so for a uniformizer π
--   v_π(det A) = v_π(d₀) + ⋯ + v_π(d_{n−1}).
-- With `Algebra.SmithLocalLength` this is the π-adic length of coker A, the cokernel of a square
-- matrix with nonzero determinant. The proof multiplies the certificate by `det-mul`, reads det D off
-- the diagonal (`Algebra.SmithEntries.smith-entry`), and uses that determinants of invertible matrices
-- are units.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 and Ch. XIII §4.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
-- The implementation lives in agda-linear-algebra (`Algebra.SmithDeterminantValuation`); this module
-- keeps the import interface used by the length modules in this library.
import Algebra.SmithDeterminantValuation
module Algebra.SmithDeterminantLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open import Algebra.SmithDeterminantValuation R E M public

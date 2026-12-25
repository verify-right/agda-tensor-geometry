{-# OPTIONS --safe --without-K #-}
-- Cokernel length of a square integer matrix: for a prime p and det A ≠ 0,
--   Σᵢ v_p(dᵢ) = v_p(det A),
-- where d₀,…,d_{n−1} are the Smith pivots of A. By `Algebra.SmithLocalLength` the left side
-- is the same for any presentation of coker A, so it is the p-adic length of coker A.
-- Lean counterpart: `Ideal.quotient_length_det`-style statement (square case, ℤ at p).
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 and Ch. XIII §4.
open import Data.Nat.Base using (ℕ; suc)
import Data.Nat.Primality as Pr

module Arithmetic.SmithDeterminantLength (q : ℕ) (pp : Pr.Prime (suc (suc q))) where

open import Data.Nat.Base using (_<_)
open import Data.Integer.Base using (ℤ) renaming (0ℤ to 0ℤ)
import Data.Integer.Properties as ZP
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Freyd.RelativeImage ZP.+-*-commutativeRing using (Through)
open import Integer.EuclideanInstance using (euclidean; measure; smith)
import Algebra.EuclideanSmith ZP.+-*-commutativeRing euclidean measure as S
open import Algebra.SmithDivisors ZP.+-*-commutativeRing using (factor)
open import Algebra.UniformizerValuation ZP.+-*-commutativeRing using (valuation)
open import Algebra.SmithLocalExponents ZP.+-*-commutativeRing using (vsum)
open import Algebra.UniformizerValuationInteger q pp using (ℤ-uniformizer)
import Algebra.SmithDeterminantLength ZP.+-*-commutativeRing euclidean measure as G
import Algebra.SmithLocalLength ZP.+-*-commutativeRing euclidean measure as L

private variable m n k : ℕ

-- v_p(det A) = Σ v_p(dᵢ) for the pivots of the Smith form of A.
det-valuation : {A : Matrix n n} (d≢0 : ¬ det A P.≡ 0ℤ) →
  let nz = G.det-pivots-nz (smith A) d≢0 in
  valuation ℤ-uniformizer (det A) (G.det-nz ℤ-uniformizer (smith A) nz)
    P.≡ vsum ℤ-uniformizer (factor (S.Result.normal (smith A))) n nz
det-valuation {n = n} {A} d≢0 = G.det-valuation {n = n} ℤ-uniformizer {A} (smith A) (G.det-pivots-nz (smith A) d≢0)

-- The sum of pivot exponents is an invariant of coker A: it agrees for presentations
-- that factor through each other (possibly with different numbers of rows).
length-invariant : {A : Matrix m n} {B : Matrix k n} → Through A B → Through B A → ∀ j
  (nz : ∀ i → i < j → ¬ (factor (S.Result.normal (smith A)) i P.≡ 0ℤ))
  (nz′ : ∀ i → i < j → ¬ (factor (S.Result.normal (smith B)) i P.≡ 0ℤ)) →
  vsum ℤ-uniformizer (factor (S.Result.normal (smith A))) j nz
    P.≡ vsum ℤ-uniformizer (factor (S.Result.normal (smith B))) j nz′
length-invariant f g j nz nz′ = L.local-length-presentation ℤ-uniformizer (smith _) (smith _) f g j nz nz′

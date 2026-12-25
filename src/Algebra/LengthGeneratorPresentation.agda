{-# OPTIONS --safe --without-K #-}
-- Adding generators does not change length. For a square A (n × n) with det A ≠ 0 and any C (b × n), the matrix
-- [I C; 0 A] (`Algebra.LengthPresentationChange.presentation-with-generators`) is square of size b+n and
--     vsum(smith [I C; 0 A]) = vsum(smith A),
-- since `valuation-ut` gives v(det [I C; 0 A]) = v(det I) + v(det A) and det I = 1 has valuation 0.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthGeneratorPresentation {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.Determinant R using (det; det-identity)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; valuation-one)
open import Algebra.SmithLocalExponents R using (vsum; exponent-cong)
open import Algebra.SmithDeterminantLength R E M using (det-valuation; det-nz; det-pivots-nz)
open import Algebra.LengthAdditive R using (valuation-ut; det-ut-nz)
open import Algebra.LengthPresentationChange R using (presentation-with-generators)

vsum-generators : (U : Uniformizer) {b n : ℕ} (C : Matrix b n) {A : Matrix n n}
  (rA : S.Result A) (nzA : ∀ i → i < n → ¬ (factor (S.Result.normal rA) i ≈ 0#)) →
  (nzH : ∀ i → i < b ℕ.+ n → ¬ (factor (S.Result.normal (S.smith (presentation-with-generators C A))) i ≈ 0#)) →
  vsum U (factor (S.Result.normal (S.smith (presentation-with-generators C A)))) (b ℕ.+ n) nzH
    P.≡ vsum U (factor (S.Result.normal rA)) n nzA
vsum-generators U {b} {n} C {A} rA nzA nzH =
  P.trans (P.sym (det-valuation U rH nzH))
    (P.trans (P.trans (exponent-cong U (det-nz U rH nzH) (det-ut-nz U I C A i≢0 a≢0) refl)
      (P.trans (valuation-ut U I C A i≢0 a≢0)
        (P.cong (ℕ._+ valuation U (det A) a≢0) (P.trans (exponent-cong U i≢0 1≢0 (det-identity b)) (valuation-one U 1≢0)))))
      (det-valuation U rA nzA))
  where
  rH = S.smith (presentation-with-generators C A)
  a≢0 = det-nz U rA nzA
  1≢0 : ¬ (1# ≈ 0#)
  1≢0 e = a≢0 (trans (sym (*-identityʳ _)) (trans (*-congˡ e) (zeroʳ _)))
  i≢0 : ¬ (det (I {b}) ≈ 0#)
  i≢0 z = 1≢0 (trans (sym (det-identity b)) z)

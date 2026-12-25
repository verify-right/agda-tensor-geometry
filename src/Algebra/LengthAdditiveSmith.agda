{-# OPTIONS --safe --without-K #-}
-- Additivity of cokernel length for an extension presented by a block-triangular matrix.
-- Let B (k × k) present N, S (n × n) present M/N, and let H (k+n square) present M, where H is
-- equivalent to [B C; 0 S] (invertible row and column changes, e.g. reordering generators).
-- If det B, det S ≠ 0, the π-adic pivot sums satisfy
--     vsum(H) = vsum(B) + vsum(S),      i.e.   len M = len N + len (M/N).
-- Proof: det-valuation turns pivot sums into determinant valuations; `valuation-equivalent` and
-- `valuation-ut` split the determinant of H.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthAdditiveSmith {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.Equivalence R using (Equivalent)
open import Matrix.Determinant R using (det)
open import Matrix.BlockTriangularDeterminant R using (ut)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation)
open import Algebra.SmithLocalExponents R using (vsum)
open import Algebra.SmithDeterminantLength R E M using (det-valuation; det-nz)
import Algebra.DeterminantEquivalent R as DE
open import Algebra.LengthAdditive R using (valuation-ut; det-ut-nz)

length-additive : (U : Uniformizer) {k n : ℕ}
  {H : Matrix (k ℕ.+ n) (k ℕ.+ n)} {B : Matrix k k} {Sm : Matrix n n} (C : Matrix k n)
  (rH : S.Result H) (rB : S.Result B) (rS : S.Result Sm)
  (nzH : ∀ i → i < k ℕ.+ n → ¬ (factor (S.Result.normal rH) i ≈ 0#))
  (nzB : ∀ i → i < k → ¬ (factor (S.Result.normal rB) i ≈ 0#))
  (nzS : ∀ i → i < n → ¬ (factor (S.Result.normal rS) i ≈ 0#)) →
  Equivalent (ut B C Sm) H →
  vsum U (factor (S.Result.normal rH)) (k ℕ.+ n) nzH
    P.≡ vsum U (factor (S.Result.normal rB)) k nzB ℕ.+ vsum U (factor (S.Result.normal rS)) n nzS
length-additive U {k} {n} {H} {B} {Sm} C rH rB rS nzH nzB nzS eq =
  P.trans (P.sym (det-valuation U rH nzH))
    (P.trans (P.sym (DE.valuation-equivalent eq U u≢0 (det-nz U rH nzH)))
      (P.trans (valuation-ut U B C Sm b≢0 s≢0)
        (P.cong₂ ℕ._+_ (det-valuation U rB nzB) (det-valuation U rS nzS))))
  where
  b≢0 = det-nz U rB nzB
  s≢0 = det-nz U rS nzS
  u≢0 = det-ut-nz U B C Sm b≢0 s≢0

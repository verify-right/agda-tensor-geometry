{-# OPTIONS --safe --without-K #-}
-- Additivity of cokernel length for presentations that agree up to mutual factorization.
-- As in `Algebra.LengthAdditiveSmith`, B (k × k) presents N, S (n × n) presents M/N, and
-- H (k+n square) presents M. Here H and [B C; 0 S] need only factor through each other, i.e. present
-- the same module (`Algebra.SmithPresentation`), not be equivalent. Then
--     vsum(H) = vsum(B) + vsum(S),      i.e.   len M = len N + len (M/N).
-- Proof: `local-length-presentation` replaces H by [B C; 0 S]; then `det-valuation` and
-- `valuation-ut` split the determinant.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.LengthAdditiveThrough {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R) (M : Algebra.EuclideanMeasure.Measure R E) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Freyd.RelativeImage R using (Through)
open import Matrix.BlockTriangularDeterminant R using (ut)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor)
open import Algebra.UniformizerValuation R using (Uniformizer)
open import Algebra.SmithLocalExponents R using (vsum)
open import Algebra.SmithDeterminantLength R E M using (det-valuation; det-nz; det-pivots-nz)
open import Algebra.SmithLocalLength R E M using (local-length-presentation)
open import Algebra.LengthAdditive R using (valuation-ut; det-ut-nz)

length-additive-through : (U : Uniformizer) {k n : ℕ}
  {H : Matrix (k ℕ.+ n) (k ℕ.+ n)} {B : Matrix k k} {Sm : Matrix n n} (C : Matrix k n)
  (rH : S.Result H) (rB : S.Result B) (rS : S.Result Sm)
  (nzH : ∀ i → i < k ℕ.+ n → ¬ (factor (S.Result.normal rH) i ≈ 0#))
  (nzB : ∀ i → i < k → ¬ (factor (S.Result.normal rB) i ≈ 0#))
  (nzS : ∀ i → i < n → ¬ (factor (S.Result.normal rS) i ≈ 0#)) →
  Through H (ut B C Sm) → Through (ut B C Sm) H →
  vsum U (factor (S.Result.normal rH)) (k ℕ.+ n) nzH
    P.≡ vsum U (factor (S.Result.normal rB)) k nzB ℕ.+ vsum U (factor (S.Result.normal rS)) n nzS
length-additive-through U {k} {n} {H} {B} {Sm} C rH rB rS nzH nzB nzS f g =
  P.trans (local-length-presentation U rH rT f g (k ℕ.+ n) nzH nzT)
    (P.trans (P.sym (det-valuation U rT nzT)) (P.trans (valuation-ut U B C Sm b≢0 s≢0)
      (P.cong₂ ℕ._+_ (det-valuation U rB nzB) (det-valuation U rS nzS))))
  where
  b≢0 = det-nz U rB nzB
  s≢0 = det-nz U rS nzS
  rT = S.smith (ut B C Sm)
  nzT = det-pivots-nz rT (det-ut-nz U B C Sm b≢0 s≢0)

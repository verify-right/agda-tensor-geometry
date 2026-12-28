{-# OPTIONS --safe --without-K #-}
-- The two Smith implementations give the same p-adic valuation of a determinant.
--
-- `Arithmetic.SmithValuation.valuation-det` (pivots of `Integer.Smith`, valuation on ℕ) and
-- `Arithmetic.SmithDeterminantLength.det-valuation` (pivots of the Euclidean Smith form, valuation on ℤ) both
-- compute v_p(det A).  The two valuations agree (`NumberTheory.ValuationAgreement.valuation-abs`), so the two
-- pivot sums are equal (`sum-agree`).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithValuationLink (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Integer.Base as ℤ using (+0; ∣_∣)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Nullary using (¬_)
open import Algebra.UniformizerValuationInteger q pp using (ℤ-uniformizer)
open import NumberTheory.ValuationAgreement q pp using (nonzero-abs; valuation-abs)
import NumberTheory.Valuation q as NV
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Fin.Base using (Fin)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Integer.EuclideanInstance using (euclidean; measure; smith)
import Algebra.EuclideanSmith ZP.+-*-commutativeRing euclidean measure as S
open import Algebra.SmithDivisors ZP.+-*-commutativeRing using (factor)
open import Algebra.SmithLocalExponents ZP.+-*-commutativeRing using (vsum)
import Algebra.SmithDeterminantLength ZP.+-*-commutativeRing euclidean measure as G
import Arithmetic.SmithDeterminantLength q pp as D
import Arithmetic.SmithValuation q pp as V
open import Arithmetic.SmithDeterminant using (diag)
open import Arithmetic.DeterminantBudget using (sumN)

-- The pivot sums of the two Smith implementations agree: both equal v_p(det A).
sum-agree : ∀ {n} (A : Matrix n n) (d≢0 : ¬ det A ≡ +0) →
  let nz = G.det-pivots-nz (smith A) d≢0 in
  vsum ℤ-uniformizer (factor (S.Result.normal (smith A))) n nz
    ≡ sumN (λ i → NV.exponent (proj₁ (V.valuation-det A d≢0) i))
sum-agree {n} A d≢0 = P.trans (P.sym (D.det-valuation {n = n} {A} d≢0))
  (P.trans (valuation-abs (det A) (G.det-nz ℤ-uniformizer (smith A) (G.det-pivots-nz (smith A) d≢0)))
    (P.trans (NV.exponent-unique (NV.factorize ∣ det A ∣ {{nonzero-abs (G.det-nz ℤ-uniformizer (smith A) (G.det-pivots-nz (smith A) d≢0))}})
                                 (proj₁ (proj₂ (V.valuation-det A d≢0))))
             (proj₂ (proj₂ (V.valuation-det A d≢0)))))

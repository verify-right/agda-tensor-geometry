{-# OPTIONS --safe --without-K #-}
-- The uniformizer valuation on ℤ agrees with the factorization exponent of ∣x∣.
--
-- `Algebra.UniformizerValuationInteger` (generic, on ℤ) and `NumberTheory.Valuation` (on ℕ) define
-- v_p independently.  If x = p^e·u with p ∤ u, then ∣x∣ = p^e·∣u∣ with p ∤ ∣u∣, and exponents of
-- factorizations are unique (`NumberTheory.Valuation.exponent-unique`).  Hence
-- `Arithmetic.SmithValuation.valuation-det` (pivots of `Integer.Smith`) and
-- `Arithmetic.SmithDeterminantLength.det-valuation` (pivots of the Euclidean Smith form) state the same
-- fact about v_p(det A); `sum-agree` compares the two pivot sums through it.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithValuationLink (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (_^_; NonZero)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Integer.Base as ℤ using (ℤ; +_; +0; ∣_∣)
import Data.Integer.Properties as ZP
import Data.Integer.Divisibility.Signed as ZD
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Nullary using (¬_)
open import Algebra.UniformizerValuationInteger q pp using (ℤ-uniformizer; from; to)
open import Algebra.UniformizerValuation ZP.+-*-commutativeRing using (πpow; Factorization; factorize; valuation)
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

private p = suc (suc q)

abs-πpow : ∀ e → ∣ πpow ℤ-uniformizer e ∣ ≡ p ^ e
abs-πpow ℕ.zero = P.refl
abs-πpow (suc e) = P.trans (ZP.abs-* (+ p) (πpow ℤ-uniformizer e)) (P.cong (p ℕ.*_) (abs-πpow e))

nonzero-abs : ∀ {x} → ¬ x ≡ +0 → NonZero ∣ x ∣
nonzero-abs x≢0 = ℕ.≢-nonZero (λ e → x≢0 (ZP.∣n∣≡0⇒n≡0 e))

-- A uniformizer factorization of x gives an NV-factorization of ∣x∣.
abs-factorization : ∀ {x} → Factorization ℤ-uniformizer x → NV.Factorization ∣ x ∣
abs-factorization {x} F = NV.factorization (Factorization.exponent F) ∣ Factorization.unit F ∣
  (P.trans (P.cong ∣_∣ (Factorization.equation F))
     (P.trans (ZP.abs-* (πpow ℤ-uniformizer (Factorization.exponent F)) (Factorization.unit F))
              (P.cong (ℕ._* ∣ Factorization.unit F ∣) (abs-πpow (Factorization.exponent F)))))
  (λ h → Factorization.coprime F (to (ZD.∣ᵤ⇒∣ h)))
  where open Factorization

-- v_p on ℤ (uniformizer) equals the exponent in the factorization of ∣x∣.
valuation-abs : ∀ x (x≢0 : ¬ x ≡ +0) →
  valuation ℤ-uniformizer x x≢0 ≡ NV.exponent (NV.factorize ∣ x ∣ {{nonzero-abs x≢0}})
valuation-abs x x≢0 =
  NV.exponent-unique (abs-factorization (factorize ℤ-uniformizer x x≢0)) (NV.factorize ∣ x ∣ {{nonzero-abs x≢0}})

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
